use std::collections::{HashMap, HashSet};
use std::sync::atomic::{AtomicU64, Ordering};
use std::sync::{Condvar, Mutex, OnceLock, RwLock};
use std::time::Instant;

use crate::bigint::BigUint;

/// Proven upper limit up to which 12-base Miller-Rabin [2..37] is 100% deterministic
/// (Sorenson & Webster 2017, Math. Comp. 86).
pub const SORENSON_WEBSTER_LIMIT: u128 = 3_317_044_064_679_887_385_961_981;

pub static LARGE_PRIMES_CERTIFIED: AtomicU64 = AtomicU64::new(0);
pub static LARGE_PRIMES_UNPROVED: AtomicU64 = AtomicU64::new(0);

pub fn large_prime_stats() -> (u64, u64) {
    (
        LARGE_PRIMES_CERTIFIED.load(Ordering::Relaxed),
        LARGE_PRIMES_UNPROVED.load(Ordering::Relaxed),
    )
}

#[inline]
pub fn profile_slow_enabled() -> bool {
    static PROF: OnceLock<bool> = OnceLock::new();
    *PROF.get_or_init(|| std::env::var_os("SOLITARY10_PROFILE").is_some())
}

pub struct PrimeTable {
    pub primes: Vec<u64>,
    pub primes_1mod10_20k: Vec<u64>,
    is_comp: Vec<bool>,
}

impl PrimeTable {
    pub fn new(limit: usize) -> Self {
        let mut is_comp = vec![false; limit + 1];
        is_comp[0] = true;
        if limit >= 1 {
            is_comp[1] = true;
        }
        let mut p = 2;
        while p * p <= limit {
            if !is_comp[p] {
                let mut m = p * p;
                while m <= limit {
                    is_comp[m] = true;
                    m += p;
                }
            }
            p += 1;
        }
        let mut primes = Vec::new();
        let mut primes_1mod10_20k = Vec::new();
        for (i, &c) in is_comp.iter().enumerate() {
            if !c {
                let p = i as u64;
                primes.push(p);
                if p <= 20_000 && p % 10 == 1 {
                    primes_1mod10_20k.push(p);
                }
            }
        }
        Self {
            primes,
            primes_1mod10_20k,
            is_comp,
        }
    }

    pub fn is_prime(&self, n: u64) -> bool {
        if (n as usize) < self.is_comp.len() {
            return !self.is_comp[n as usize];
        }
        is_prime_u64(n)
    }

    pub fn next_prime_ge_checked(&self, start: u64) -> Option<u64> {
        const MAX_U64_PRIME: u64 = 18_446_744_073_709_551_557; // 2^64 - 59
        if start > MAX_U64_PRIME {
            return None;
        }
        if start <= 2 {
            return Some(2);
        }
        if let Some(&last_p) = self.primes.last() {
            if start <= last_p {
                let idx = self.primes.partition_point(|&p| p < start);
                return self.primes.get(idx).copied();
            }
        }
        let mut n = start | 1;
        while !self.is_prime(n) {
            n = n.checked_add(2)?;
        }
        Some(n)
    }

    /// Index of first prime >= start inside `self.primes` (for fast slice iteration).
    #[inline]
    pub fn prime_index_ge(&self, start: u64) -> usize {
        self.primes.partition_point(|&p| p < start)
    }
}

#[inline]
pub fn mul_mod_u64(a: u64, b: u64, m: u64) -> u64 {
    (((a as u128) * (b as u128)) % (m as u128)) as u64
}

pub fn pow_mod_u64(mut base: u64, mut exp: u64, m: u64) -> u64 {
    if m == 1 {
        return 0;
    }
    let mut res = 1u64;
    base %= m;
    while exp > 0 {
        if exp & 1 == 1 {
            res = mul_mod_u64(res, base, m);
        }
        exp >>= 1;
        if exp > 0 {
            base = mul_mod_u64(base, base, m);
        }
    }
    res
}

struct Mont64 {
    n: u64,
    n_neg_inv: u64,
    one: u64,
}

impl Mont64 {
    #[inline]
    fn new(n: u64) -> Self {
        let mut inv = 1u64;
        for _ in 0..6 {
            inv = inv.wrapping_mul(2u64.wrapping_sub(n.wrapping_mul(inv)));
        }
        let n_neg_inv = inv.wrapping_neg();
        let one = n.wrapping_neg() % n;
        Self { n, n_neg_inv, one }
    }

    #[inline]
    fn reduce(&self, t: u128) -> u64 {
        let m = (t as u64).wrapping_mul(self.n_neg_inv);
        let (sum, carry) = t.overflowing_add((m as u128) * (self.n as u128));
        let u = (sum >> 64) as u64;
        if carry || u >= self.n {
            u.wrapping_sub(self.n)
        } else {
            u
        }
    }

    #[inline]
    fn mul(&self, a: u64, b: u64) -> u64 {
        self.reduce((a as u128) * (b as u128))
    }

    #[inline]
    fn pow(&self, mut base_m: u64, mut exp: u64) -> u64 {
        let mut res = self.one;
        while exp > 0 {
            if exp & 1 == 1 {
                res = self.mul(res, base_m);
            }
            exp >>= 1;
            if exp > 0 {
                base_m = self.mul(base_m, base_m);
            }
        }
        res
    }
}

/// Deterministic Miller-Rabin for all u64 using Montgomery arithmetic and the verified
/// 7-base Sinclair set `[2, 325, 9375, 28178, 450775, 9780504, 1795265022]`.
pub fn is_prime_u64(n: u64) -> bool {
    if n < 2 {
        return false;
    }
    const SMALL: [u64; 12] = [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37];
    for &p in &SMALL {
        if n == p {
            return true;
        }
        if n % p == 0 {
            return false;
        }
    }
    if n < 41 * 41 {
        return true;
    }
    let mont = Mont64::new(n);
    let mut d = n - 1;
    let s = d.trailing_zeros();
    d >>= s;
    let neg_one = n - mont.one;

    // Fast-path base 2 (zero divisions after Mont64 setup).
    let two_m = if mont.one >= neg_one {
        mont.one - neg_one
    } else {
        mont.one + mont.one
    };
    let mut x = mont.pow(two_m, d);
    if x != mont.one && x != neg_one {
        let mut passed = false;
        for _ in 1..s {
            x = mont.mul(x, x);
            if x == neg_one {
                passed = true;
                break;
            }
        }
        if !passed {
            return false;
        }
    }

    let r2 = (((mont.one as u128) * (mont.one as u128)) % (n as u128)) as u64;
    const SINCLAIR_REST: [u64; 6] = [325, 9375, 28178, 450775, 9780504, 1795265022];
    'bases: for &a in &SINCLAIR_REST {
        let am = a % n;
        if am == 0 {
            continue;
        }
        let a_m = mont.mul(am, r2);
        let mut x = mont.pow(a_m, d);
        if x == mont.one || x == neg_one {
            continue;
        }
        for _ in 1..s {
            x = mont.mul(x, x);
            if x == neg_one {
                continue 'bases;
            }
        }
        return false;
    }
    true
}

#[inline]
pub fn add_mod_u128(a: u128, b: u128, m: u128) -> u128 {
    let a = a % m;
    let b = b % m;
    if a >= m - b {
        a - (m - b)
    } else {
        a + b
    }
}

#[inline]
fn mul_wide_u128(a: u128, b: u128) -> (u128, u128) {
    let a0 = a as u64 as u128;
    let a1 = a >> 64;
    let b0 = b as u64 as u128;
    let b1 = b >> 64;

    let p00 = a0 * b0;
    let p01 = a0 * b1;
    let p10 = a1 * b0;
    let p11 = a1 * b1;

    let mid = (p00 >> 64) + (p01 as u64 as u128) + (p10 as u64 as u128);
    let lo = (p00 as u64 as u128) | (mid << 64);
    let hi = p11 + (p01 >> 64) + (p10 >> 64) + (mid >> 64);
    (hi, lo)
}

#[inline]
fn mul_mod_u128_slow(mut a: u128, mut b: u128, m: u128) -> u128 {
    a %= m;
    b %= m;
    if a <= (u64::MAX as u128) && b <= (u64::MAX as u128) {
        return (a * b) % m;
    }
    let mut res = 0u128;
    while b > 0 {
        if b & 1 == 1 {
            res = add_mod_u128(res, a, m);
        }
        b >>= 1;
        if b > 0 {
            a = add_mod_u128(a, a, m);
        }
    }
    res
}

struct Mont128 {
    m: u128,
    neg_inv: u128,
    r1: u128,
    r2: u128,
}

impl Mont128 {
    fn new(m: u128) -> Self {
        debug_assert!(m >= 3 && m & 1 == 1);
        let mut inv = 1u128;
        for _ in 0..7 {
            inv = inv.wrapping_mul(2u128.wrapping_sub(m.wrapping_mul(inv)));
        }
        debug_assert_eq!(m.wrapping_mul(inv), 1);
        let neg_inv = inv.wrapping_neg();
        let r1 = m.wrapping_neg() % m;
        let r2 = mul_mod_u128_slow(r1, r1, m);
        Self { m, neg_inv, r1, r2 }
    }

    #[inline]
    fn reduce(&self, hi: u128, lo: u128) -> u128 {
        let q = lo.wrapping_mul(self.neg_inv);
        let (qh, ql) = mul_wide_u128(q, self.m);
        let (_, carry_lo) = lo.overflowing_add(ql);
        let (t, c1) = hi.overflowing_add(qh);
        let (res, c2) = t.overflowing_add(carry_lo as u128);
        if c1 || c2 || res >= self.m {
            res.wrapping_sub(self.m)
        } else {
            res
        }
    }

    #[inline]
    fn mul(&self, a: u128, b: u128) -> u128 {
        let (hi, lo) = mul_wide_u128(a, b);
        self.reduce(hi, lo)
    }

    #[inline]
    fn add(&self, a: u128, b: u128) -> u128 {
        let (s, c) = a.overflowing_add(b);
        if c || s >= self.m {
            s.wrapping_sub(self.m)
        } else {
            s
        }
    }

    #[inline]
    fn sub(&self, a: u128, b: u128) -> u128 {
        if a >= b {
            a - b
        } else {
            self.m - (b - a)
        }
    }

    #[inline]
    fn to_mont(&self, a: u128) -> u128 {
        let a = a % self.m;
        self.mul(a, self.r2)
    }

    #[inline]
    fn from_mont(&self, x: u128) -> u128 {
        self.reduce(0, x)
    }

    fn pow_mont(&self, mut b_mont: u128, mut exp: u128) -> u128 {
        let mut res = self.r1;
        while exp > 0 {
            if exp & 1 == 1 {
                res = self.mul(res, b_mont);
            }
            exp >>= 1;
            if exp > 0 {
                b_mont = self.mul(b_mont, b_mont);
            }
        }
        res
    }

    fn pow(&self, base: u128, exp: u128) -> u128 {
        self.from_mont(self.pow_mont(self.to_mont(base), exp))
    }
}

pub fn mul_mod_u128(a: u128, b: u128, m: u128) -> u128 {
    mul_mod_u128_slow(a, b, m)
}

pub fn pow_mod_u128(mut base: u128, mut exp: u128, m: u128) -> u128 {
    if m == 1 {
        return 0;
    }
    if m > u64::MAX as u128 && (m & 1) == 1 {
        return Mont128::new(m).pow(base, exp);
    }
    let mut res = 1u128;
    base %= m;
    while exp > 0 {
        if exp & 1 == 1 {
            res = mul_mod_u128(res, base, m);
        }
        exp >>= 1;
        if exp > 0 {
            base = mul_mod_u128(base, base, m);
        }
    }
    res
}

pub fn gcd_u128(mut a: u128, mut b: u128) -> u128 {
    while b != 0 {
        let t = a % b;
        a = b;
        b = t;
    }
    a
}

static LUCAS_CACHE: OnceLock<RwLock<HashMap<u128, Option<bool>>>> = OnceLock::new();
const LUCAS_CACHE_CAP: usize = 50_000;

fn lucas_cache() -> &'static RwLock<HashMap<u128, Option<bool>>> {
    LUCAS_CACHE.get_or_init(|| RwLock::new(HashMap::with_capacity(1024)))
}

/// Single-base Lucas primality certificate: if there exists `a` coprime to `n` such that
/// `a^(n-1) ≡ 1 (mod n)` and `a^((n-1)/q) ≢ 1 (mod n)` for all prime factors `q | (n - 1)`,
/// then `ord_n(a) = n - 1`, forcing `φ(n) = n - 1` and hence `n` prime unconditionally.
fn lucas_certify_u128(n: u128) -> Option<bool> {
    if let Ok(guard) = lucas_cache().read() {
        if let Some(&cached) = guard.get(&n) {
            return cached;
        }
    }
    let prof_t0 = if profile_slow_enabled() {
        Some(Instant::now())
    } else {
        None
    };
    let mut res = None;
    let nm1 = n - 1;
    let mut rem = nm1;
    let mut primes_nm1: Vec<u128> = Vec::new();
    if rem % 2 == 0 {
        primes_nm1.push(2);
        while rem % 2 == 0 {
            rem /= 2;
        }
    }
    let mut d = 3u128;
    while d <= 20_000 && d * d <= rem {
        if rem % d == 0 {
            primes_nm1.push(d);
            while rem % d == 0 {
                rem /= d;
            }
        }
        d += 2;
    }
    if rem > 1 {
        factor_u128_rec(rem, &mut primes_nm1);
    }
    primes_nm1.sort_unstable();
    primes_nm1.dedup();

    let mont = Mont128::new(n);
    let nm1_m = mont.to_mont(nm1);
    for a in 2u128..=250 {
        if gcd_u128(a, n) != 1 {
            res = Some(false);
            break;
        }
        let a_m = mont.to_mont(a);
        if mont.pow_mont(a_m, nm1) != mont.r1 {
            res = Some(false);
            break;
        }
        let _ = nm1_m;
        let mut all_ok = true;
        for &q in &primes_nm1 {
            if mont.pow_mont(a_m, nm1 / q) == mont.r1 {
                all_ok = false;
                break;
            }
        }
        if all_ok {
            res = Some(true);
            break;
        }
    }
    if let Ok(mut guard) = lucas_cache().write() {
        if guard.len() < LUCAS_CACHE_CAP {
            guard.insert(n, res);
        }
    }
    if let Some(t0) = prof_t0 {
        let ms = t0.elapsed().as_millis();
        if ms >= 100 {
            eprintln!("[slow lucas] {}ms n={}", ms, n);
        }
    }
    res
}

/// 15-base Miller-Rabin primality test (deterministic up to `SORENSON_WEBSTER_LIMIT`;
/// returning `false` proves compositeness unconditionally for any `u128`).
pub fn is_probable_prime_u128(n: u128) -> bool {
    if n < 2 {
        return false;
    }
    if n <= u64::MAX as u128 {
        return is_prime_u64(n as u64);
    }
    const BASES: [u128; 15] = [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47];
    for &p in &BASES {
        if n % p == 0 {
            return false;
        }
    }
    let mut d = n - 1;
    let s = d.trailing_zeros();
    d >>= s;
    let mont = Mont128::new(n);
    let one_m = mont.r1;
    let nm1_m = mont.to_mont(n - 1);
    'bases: for &a in &BASES {
        let mut x = mont.pow_mont(mont.to_mont(a), d);
        if x == one_m || x == nm1_m {
            continue;
        }
        for _ in 1..s {
            x = mont.mul(x, x);
            if x == nm1_m {
                continue 'bases;
            }
        }
        return false;
    }
    true
}

/// Exact integer floor `k`-th root of `n` (`k >= 1`) without floating-point rounding.
pub fn iroot_u128(n: u128, k: u32) -> u128 {
    assert!(k >= 1);
    if n <= 1 || k == 1 {
        return n;
    }
    let max_bits = 128u32.div_ceil(k);
    let mut hi: u128 = if max_bits >= 128 {
        u128::MAX
    } else {
        (1u128 << max_bits) - 1
    };
    let mut lo: u128 = 1;
    while lo < hi {
        let mid = lo + (hi - lo).div_ceil(2);
        match mid.checked_pow(k) {
            Some(p) if p <= n => lo = mid,
            _ => hi = mid - 1,
        }
    }
    lo
}

/// Given composite `n > 1` with no prime factor `<= 20_000`, returns `Some(r)` if `n = r^k`
/// for some `k >= 2`, or `None` to prove `n` has at least two distinct prime factors.
/// Why `[2, 3, 5, 7]` suffices: `20_001^9 > u128::MAX`, so any prime-power exponent is `<= 8`.
pub fn exact_prime_power_root_above_20k(n: u128) -> Option<u128> {
    for k in [2u32, 3, 5, 7] {
        let r = iroot_u128(n, k);
        if r.checked_pow(k) == Some(n) {
            return Some(r);
        }
    }
    None
}

pub fn is_prime_u128(n: u128) -> bool {
    if !is_probable_prime_u128(n) {
        return false;
    }
    if n < SORENSON_WEBSTER_LIMIT {
        return true;
    }
    match lucas_certify_u128(n) {
        Some(true) => {
            LARGE_PRIMES_CERTIFIED.fetch_add(1, Ordering::Relaxed);
            true
        }
        Some(false) => false,
        None => {
            LARGE_PRIMES_UNPROVED.fetch_add(1, Ordering::Relaxed);
            true
        }
    }
}

fn pollard_rho_u128(n: u128) -> u128 {
    if n % 2 == 0 {
        return 2;
    }
    if n <= u64::MAX as u128 {
        let n64 = n as u64;
        for c in 1u64..64 {
            let mut y = 2u64;
            let mut r = 1usize;
            let mut q = 1u64;
            let mut g = 1u64;
            let mut x = 0u64;
            let mut ys = 0u64;
            let m = 256usize;
            while g == 1 {
                x = y;
                for _ in 0..r {
                    y = (mul_mod_u64(y, y, n64) + c) % n64;
                }
                let mut k = 0usize;
                while k < r && g == 1 {
                    ys = y;
                    let lim = m.min(r - k);
                    for _ in 0..lim {
                        y = (mul_mod_u64(y, y, n64) + c) % n64;
                        let diff = x.abs_diff(y);
                        q = mul_mod_u64(q, diff, n64);
                    }
                    g = gcd_u128(q as u128, n) as u64;
                    k += m;
                }
                r <<= 1;
            }
            if g == n64 {
                loop {
                    ys = (mul_mod_u64(ys, ys, n64) + c) % n64;
                    let diff = x.abs_diff(ys);
                    g = gcd_u128(diff as u128, n) as u64;
                    if g > 1 {
                        break;
                    }
                }
            }
            if g < n64 {
                return g as u128;
            }
        }
        return n;
    }
    let mont = Mont128::new(n);
    for c in 1u128..64 {
        let c_m = mont.to_mont(c);
        let mut y = mont.to_mont(2);
        let mut r = 1usize;
        let mut q = mont.r1;
        let mut g = 1u128;
        let mut x = 0u128;
        let mut ys = 0u128;
        let m = 256usize;
        while g == 1 {
            x = y;
            for _ in 0..r {
                y = mont.add(mont.mul(y, y), c_m);
            }
            let mut k = 0usize;
            while k < r && g == 1 {
                ys = y;
                let lim = m.min(r - k);
                for _ in 0..lim {
                    y = mont.add(mont.mul(y, y), c_m);
                    let diff = if x >= y { x - y } else { y - x };
                    q = mont.mul(q, diff);
                }
                g = gcd_u128(q, n);
                k += m;
            }
            r <<= 1;
        }
        if g == n {
            loop {
                ys = mont.add(mont.mul(ys, ys), c_m);
                let diff = if x >= ys { x - ys } else { ys - x };
                g = gcd_u128(diff, n);
                if g > 1 {
                    break;
                }
            }
        }
        if g < n {
            return g;
        }
    }
    n
}

static SMALL_PRIMES_20K: OnceLock<Vec<u64>> = OnceLock::new();

fn small_primes_20k() -> &'static [u64] {
    SMALL_PRIMES_20K.get_or_init(|| PrimeTable::new(20_000).primes)
}

#[inline]
fn ecm_x_dbl(p: (u128, u128), a24: u128, mont: &Mont128) -> (u128, u128) {
    let (x, z) = p;
    let u = mont.add(x, z);
    let u2 = mont.mul(u, u);
    let v = mont.sub(x, z);
    let v2 = mont.mul(v, v);
    let diff = mont.sub(u2, v2);
    let rx = mont.mul(u2, v2);
    let rz = mont.mul(diff, mont.add(v2, mont.mul(a24, diff)));
    (rx, rz)
}

#[inline]
fn ecm_x_add(p1: (u128, u128), p2: (u128, u128), diff: (u128, u128), mont: &Mont128) -> (u128, u128) {
    let u = mont.mul(mont.sub(p1.0, p1.1), mont.add(p2.0, p2.1));
    let v = mont.mul(mont.add(p1.0, p1.1), mont.sub(p2.0, p2.1));
    let upv = mont.add(u, v);
    let umv = mont.sub(u, v);
    let rx = mont.mul(diff.1, mont.mul(upv, upv));
    let rz = mont.mul(diff.0, mont.mul(umv, umv));
    (rx, rz)
}

fn ecm_x_mul(k: u128, p: (u128, u128), a24: u128, mont: &Mont128) -> (u128, u128) {
    if k == 0 {
        return (mont.r1, 0);
    }
    if k == 1 {
        return p;
    }
    let top = 127 - k.leading_zeros();
    let mut r0 = p;
    let mut r1 = ecm_x_dbl(p, a24, mont);
    for bit in (0..top).rev() {
        if ((k >> bit) & 1) == 1 {
            r0 = ecm_x_add(r0, r1, p, mont);
            r1 = ecm_x_dbl(r1, a24, mont);
        } else {
            r1 = ecm_x_add(r0, r1, p, mont);
            r0 = ecm_x_dbl(r0, a24, mont);
        }
    }
    r0
}

/// Stage-1 Montgomery ECM for odd composites `> 2^80` (`B1 = 20_000`, up to 24 curves).
fn ecm_stage1_u128(n: u128) -> Option<u128> {
    if (n & 1) == 0 || n <= 3 {
        return None;
    }
    let mont = Mont128::new(n);
    let primes = small_primes_20k();
    for curve_id in 1u128..=24 {
        let a24 = mont.to_mont(curve_id.wrapping_mul(1_000_003).wrapping_add(7));
        let mut p = (mont.to_mont(2 + curve_id), mont.r1);
        for (idx, &sp) in primes.iter().enumerate() {
            let sp_u = sp as u128;
            let mut q = sp_u;
            while q <= 20_000 / sp_u {
                q *= sp_u;
            }
            p = ecm_x_mul(q, p, a24, &mont);
            if idx % 32 == 31 {
                let g = gcd_u128(p.1, n);
                if g > 1 {
                    if g < n && n % g == 0 {
                        return Some(g);
                    }
                    break;
                }
            }
        }
        let g = gcd_u128(p.1, n);
        if g > 1 && g < n && n % g == 0 {
            return Some(g);
        }
    }
    None
}

fn factor_u128_rec(n: u128, out: &mut Vec<u128>) {
    if n <= 1 {
        return;
    }
    if is_prime_u128(n) {
        out.push(n);
        return;
    }
    let d = if n > (1u128 << 80) {
        ecm_stage1_u128(n).unwrap_or_else(|| pollard_rho_u128(n))
    } else {
        pollard_rho_u128(n)
    };
    if d == n {
        // Fallback deterministic trial division if rho stalls (extremely rare)
        let mut t = 3u128;
        while t.checked_mul(t).map_or(false, |sq| sq <= n) {
            if n % t == 0 {
                factor_u128_rec(t, out);
                factor_u128_rec(n / t, out);
                return;
            }
            t += 2;
        }
        out.push(n);
        return;
    }
    factor_u128_rec(d, out);
    factor_u128_rec(n / d, out);
}

static FACTOR_CACHE: OnceLock<RwLock<HashMap<u128, Vec<(u128, u32)>>>> = OnceLock::new();
const FACTOR_CACHE_CAP: usize = 250_000;

fn factor_cache() -> &'static RwLock<HashMap<u128, Vec<(u128, u32)>>> {
    FACTOR_CACHE.get_or_init(|| RwLock::new(HashMap::with_capacity(4096)))
}

static IN_FLIGHT_FACTOR: OnceLock<(Mutex<HashSet<u128>>, Condvar)> = OnceLock::new();

fn in_flight_factor() -> &'static (Mutex<HashSet<u128>>, Condvar) {
    IN_FLIGHT_FACTOR.get_or_init(|| (Mutex::new(HashSet::new()), Condvar::new()))
}

struct InFlightGuard {
    key: Option<u128>,
}

impl Drop for InFlightGuard {
    fn drop(&mut self) {
        if let Some(k) = self.key {
            let (lock, cv) = in_flight_factor();
            if let Ok(mut set) = lock.lock() {
                set.remove(&k);
                cv.notify_all();
            }
        }
    }
}

pub fn factor_u128(n_orig: u128, table: &PrimeTable) -> Vec<(u128, u32)> {
    let mut _guard_flight = InFlightGuard { key: None };
    if n_orig >= 20_000 {
        if let Ok(guard) = factor_cache().read() {
            if let Some(cached) = guard.get(&n_orig) {
                return cached.clone();
            }
        }
        if n_orig > u64::MAX as u128 {
            let (lock, cv) = in_flight_factor();
            let mut set = lock.lock().unwrap();
            while set.contains(&n_orig) {
                set = cv.wait(set).unwrap();
                if let Ok(guard) = factor_cache().read() {
                    if let Some(cached) = guard.get(&n_orig) {
                        return cached.clone();
                    }
                }
            }
            set.insert(n_orig);
            _guard_flight.key = Some(n_orig);
        }
    }
    let prof_t0 = if profile_slow_enabled() {
        Some(Instant::now())
    } else {
        None
    };
    let mut n = n_orig;
    let mut raw = Vec::new();
    for &p in &table.primes {
        let pu = p as u128;
        if pu * pu > n {
            break;
        }
        while n % pu == 0 {
            raw.push(pu);
            n /= pu;
        }
        if p >= 20_000 {
            break;
        }
    }
    if n > 1 {
        factor_u128_rec(n, &mut raw);
    }
    raw.sort_unstable();
    let mut res = Vec::new();
    for p in raw {
        if let Some(last) = res.last_mut() {
            let (lp, le): &mut (u128, u32) = last;
            if *lp == p {
                *le += 1;
                continue;
            }
        }
        res.push((p, 1));
    }
    if n_orig >= 20_000 {
        if let Ok(mut guard) = factor_cache().write() {
            if guard.len() < FACTOR_CACHE_CAP {
                guard.insert(n_orig, res.clone());
            }
        }
    }
    if let Some(t0) = prof_t0 {
        let ms = t0.elapsed().as_millis();
        if ms >= 100 {
            eprintln!("[slow factor] {}ms n={}", ms, n_orig);
        }
    }
    res
}

pub fn sigma_prime_power_big(p: u128, exp: u32) -> BigUint {
    let p_big = BigUint::from_u128(p);
    let p_pow = p_big.pow_u32(exp + 1);
    let num = p_pow.sub(&BigUint::one());
    let (q, r) = num.div_rem(&BigUint::from_u128(p - 1));
    debug_assert!(r.is_zero());
    q
}

pub fn sigma_prime_power_u128(p: u128, exp: u32) -> Option<u128> {
    let mut sum = 1u128;
    let mut term = 1u128;
    for _ in 0..exp {
        term = term.checked_mul(p)?;
        sum = sum.checked_add(term)?;
    }
    Some(sum)
}

/// Exact multiplicative order of `a` modulo prime `q` using pre-factored `q - 1`.
pub fn mult_order_prime_with_facs(a: u128, q: u128, qm1_facs: &[(u128, u32)]) -> u128 {
    let a = a % q;
    debug_assert!(a != 0);
    if q == 2 {
        return 1;
    }
    let mut ord = q - 1;
    for &(pf, _) in qm1_facs {
        while ord % pf == 0 && pow_mod_u128(a, ord / pf, q) == 1 {
            ord /= pf;
        }
    }
    ord
}

/// Exact multiplicative order of `a` modulo prime `q` (`a % q != 0`).
pub fn mult_order_prime_u128(a: u128, q: u128, table: &PrimeTable) -> u128 {
    let a = a % q;
    debug_assert!(a != 0);
    if q == 2 {
        return 1;
    }
    if q <= u64::MAX as u128 {
        return mult_order_prime_u64(a as u64, q as u64, table) as u128;
    }
    let mut ord = q - 1;
    let facs = factor_u128(ord, table);
    for (pf, _) in facs {
        while ord % pf == 0 && pow_mod_u128(a, ord / pf, q) == 1 {
            ord /= pf;
        }
    }
    ord
}

/// Exact multiplicative order of `a` modulo prime `q` (`q` odd or 2, `a % q != 0`).
pub fn mult_order_prime_u64(a: u64, q: u64, table: &PrimeTable) -> u64 {
    debug_assert!(a % q != 0);
    if q == 2 {
        return 1;
    }
    let mut ord = q - 1;
    let facs = factor_u128(ord as u128, table);
    for (pf, _) in facs {
        let pf64 = pf as u64;
        while ord % pf64 == 0 && pow_mod_u64(a, ord / pf64, q) == 1 {
            ord /= pf64;
        }
    }
    ord
}

/// Exact v_q(sigma(p^{exp})) for prime q != p and even exp >= 2.
pub fn vp_sigma_prime_power(q: u64, p: u128, exp: u32, table: &PrimeTable) -> u32 {
    let q128 = q as u128;
    debug_assert!(q128 != p && exp % 2 == 0);
    let d = exp as u64 + 1;
    if q == 2 {
        return 0;
    }
    if p % q128 == 1 {
        return vp_u64(d, q);
    }
    let f = mult_order_prime_u128(p, q128, table) as u64;
    if d % f != 0 {
        return 0;
    }
    vp_pow_minus_one_u128(p, f as u128, q128) + vp_u64(d / f, q)
}

pub fn vp_u64(mut n: u64, p: u64) -> u32 {
    let mut v = 0;
    while n > 0 && n % p == 0 {
        n /= p;
        v += 1;
    }
    v
}

pub fn vp_u128(mut n: u128, p: u128) -> u32 {
    let mut v = 0;
    while n > 0 && n % p == 0 {
        n /= p;
        v += 1;
    }
    v
}

/// Exact v_q(p^f - 1) where q is odd prime dividing p^f - 1.
/// Returns None if `q^(v+1)` overflows `u128`.
pub fn vp_pow_minus_one_checked(p: u128, f: u128, q: u128) -> Option<u32> {
    let mut v = 0u32;
    let mut mod_q = q;
    loop {
        if pow_mod_u128(p, f, mod_q) != 1 {
            break;
        }
        v += 1;
        mod_q = mod_q.checked_mul(q)?;
    }
    Some(v)
}

pub fn vp_pow_minus_one_u128(p: u128, f: u128, q: u128) -> u32 {
    let mut v = 0u32;
    let mut mod_q = q;
    loop {
        if pow_mod_u128(p, f, mod_q) != 1 {
            break;
        }
        v += 1;
        match mod_q.checked_mul(q) {
            Some(next) => mod_q = next,
            None => break,
        }
    }
    v
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_arith_fundamentals() {
        let table = PrimeTable::new(100_000);
        assert!(table.is_prime(2));
        assert!(table.is_prime(3221));
        assert!(is_prime_u64(19531));
        assert!(!is_prime_u64(561));
        assert!(!is_prime_u64(341550071728321)); // strong pseudoprime to bases 2..17
        assert_eq!(mult_order_prime_u64(11, 3221, &table), 5);
        assert_eq!(vp_sigma_prime_power(3, 7, 2, &table), 1);
        assert_eq!(vp_sigma_prime_power(3, 13, 2, &table), 1);
        assert_eq!(vp_sigma_prime_power(5, 11, 8, &table), 0);
        assert_eq!(vp_sigma_prime_power(5, 11, 4, &table), 1);
        assert_eq!(vp_sigma_prime_power(5, 11, 24, &table), 2);
        let p_big = 20_011u128;
        assert_eq!(exact_prime_power_root_above_20k(p_big * p_big), Some(p_big));
        assert_eq!(exact_prime_power_root_above_20k(p_big.pow(5)), Some(p_big));
        assert_eq!(exact_prime_power_root_above_20k(p_big.pow(6)), Some(p_big.pow(3)));
        assert_eq!(exact_prime_power_root_above_20k(p_big * 20_021), None);
        assert_eq!(exact_prime_power_root_above_20k((p_big + 10) * p_big * p_big), None);
        let phi_305 = (1u128
            + 305_175_781u128
            + 305_175_781u128.pow(2)
            + 305_175_781u128.pow(3)
            + 305_175_781u128.pow(4))
            / 5;
        assert!(!is_probable_prime_u128(phi_305));

        let n1 = 87368232016235494292855682382769680247u128;
        let n2 = 154168597062479134669314941883571u128;
        let m_big = u128::MAX; // 2^128 - 1 (odd)
        for &m in &[n1, n2, m_big] {
            let mont = Mont128::new(m);
            for &(a, b) in &[
                (2u128, 3u128),
                (m - 1, m - 2),
                ((1u128 << 80) + 12345, (1u128 << 95) + 67891),
            ] {
                let got = mont.from_mont(mont.mul(mont.to_mont(a), mont.to_mont(b)));
                let expected = mul_mod_u128_slow(a, b, m);
                assert_eq!(got, expected);
            }
            assert_eq!(mont.pow(17, 123456789), pow_mod_u128(17, 123456789, m));
        }
        assert!(is_prime_u128(n1));
        let facs_n2 = factor_u128(n2, &table);
        let prod_n2: u128 = facs_n2.iter().map(|&(p, e)| p.pow(e)).product();
        assert_eq!(prod_n2, n2);
        for &(p, _) in &facs_n2 {
            assert!(is_prime_u128(p));
        }
        let n_ecm = 1_000_000_000_039u128 * 1_000_000_000_061u128;
        let facs_ecm = factor_u128(n_ecm, &table);
        assert_eq!(facs_ecm, vec![(1_000_000_000_039u128, 1), (1_000_000_000_061u128, 1)]);
    }

    #[test]
    fn test_mont64_is_prime_u64_edge_cases() {
        let table = PrimeTable::new(100_000);
        for n in 0u64..=100_000 {
            assert_eq!(is_prime_u64(n), table.is_prime(n), "mismatch at n={}", n);
        }
        assert!(!is_prime_u64(341_550_071_728_321));
        assert!(!is_prime_u64(3_825_123_056_546_413_051));
        assert!(!is_prime_u64(u64::MAX));
        assert!(is_prime_u64(u64::MAX - 58)); // 2^64 - 59 is prime
        assert_eq!(
            is_prime_u64(u64::MAX - 82),
            is_probable_prime_u128((u64::MAX - 82) as u128)
        );
        // Large 64-bit semiprime product of two 32-bit primes (< 2^32)
        assert!(!is_prime_u64(4_294_967_291u64 * 4_294_967_279u64));
        assert!(!is_prime_u64(1681));
        assert!(is_prime_u64(1693));
    }
}
