use std::collections::{BTreeSet, HashMap};
use std::fs::File;
use std::io::{BufWriter, Write};
use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::{OnceLock, RwLock};
use std::time::Instant;

use crate::arith::{
    factor_u128, is_prime_u128, mult_order_prime_u128, pow_mod_u128, sigma_prime_power_big,
    sigma_prime_power_u128, vp_sigma_prime_power, PrimeTable,
};
use crate::bigint::{BigRat, BigUint};

#[derive(Clone, Debug)]
pub enum LeanPratt {
    Small,
    Pratt(u128, Vec<(u128, u32, LeanPratt)>),
}

#[derive(Clone, Debug)]
pub enum LeanOrderReason {
    Self_,
    V3Exhausted,
    V5Exhausted,
    EvenPeriod(u128, Vec<(u128, u32, LeanPratt)>),
    OddOrderEscape(u128, Vec<(u128, u32, LeanPratt)>, u128, LeanPratt),
}

#[derive(Clone, Debug)]
pub enum LeanWitness5 {
    Comp(u128),
    Esc(u128, LeanPratt),
}

#[derive(Clone, Debug)]
pub enum LeanCertTree {
    UbPrune(Vec<u128>, Vec<(u128, u128)>),
    LbPrune,
    V3Overflow,
    V3Missing,
    V5Overflow,
    V5Missing,
    Mod4Prune,
    Mod8Prune,
    ForceOverflow(u128, u32, u128, LeanPratt),
    ForceFactor(u128, u32, u128, LeanPratt, Box<LeanCertTree>),
    OrderRefute(u128, Vec<(u128, LeanOrderReason)>),
    SplitFree(u128, Box<LeanCertTree>, Box<LeanCertTree>),
    BranchPrime(
        u128,
        Vec<(u128, LeanPratt, LeanCertTree)>,
        Vec<(u128, u128)>,
        Box<LeanCertTree>,
    ),
    V5SplitOverflow(u128, Vec<(u128, LeanPratt)>, Box<LeanCertTree>),
    V5SplitForce(
        u128,
        Vec<(u128, LeanPratt)>,
        Box<LeanCertTree>,
        Box<LeanCertTree>,
    ),
    LbCursorBump(u128, Box<LeanCertTree>),
    BranchPrime5(
        u128,
        Vec<(u128, LeanPratt, LeanCertTree)>,
        Vec<LeanWitness5>,
        Box<LeanCertTree>,
    ),
    MagPrune(Vec<u128>, Vec<(u128, u128)>),
}

impl LeanCertTree {
    pub fn node_count(&self) -> usize {
        match self {
            LeanCertTree::ForceFactor(_, _, _, _, ch) => 1 + ch.node_count(),
            LeanCertTree::SplitFree(_, a, b) => 1 + a.node_count() + b.node_count(),
            LeanCertTree::BranchPrime(_, cands, _, tail)
            | LeanCertTree::BranchPrime5(_, cands, _, tail) => {
                1 + tail.node_count() + cands.iter().map(|(_, _, c)| c.node_count()).sum::<usize>()
            }
            LeanCertTree::V5SplitOverflow(_, _, ch) => 1 + ch.node_count(),
            LeanCertTree::V5SplitForce(_, _, a, b) => 1 + a.node_count() + b.node_count(),
            LeanCertTree::LbCursorBump(_, ch) => 1 + ch.node_count(),
            _ => 1,
        }
    }
}

#[derive(Clone, Debug)]
struct ExportState {
    target_omega: usize,
    fixed: Vec<(u128, u32)>,
    free: Vec<(u128, u32)>,
    cursor: u128,
    e5: u32,
    v3_fixed: u32,
    v5_fixed: u32,
    mod8_fixed: u8,
    forbid_v5: Vec<u128>,
    forced_v5: Vec<u128>,
}

impl ExportState {
    fn known(&self) -> Vec<u128> {
        let mut out = Vec::with_capacity(self.fixed.len() + self.free.len());
        for &(p, _) in &self.fixed {
            out.push(p);
        }
        for &(p, _) in &self.free {
            out.push(p);
        }
        out
    }

    fn used(&self) -> usize {
        self.fixed.len() + self.free.len()
    }

    fn remaining_slots(&self) -> usize {
        self.target_omega - self.used()
    }

    fn sigma_mod8_step(p: u128, exp: u32) -> u8 {
        let half = (exp / 2) as u128;
        ((1u128 + half * ((p % 8) + 1)) % 8) as u8
    }

    fn with_forced_free(&self, q: u128) -> Self {
        let mut nxt = self.clone();
        nxt.free.insert(0, (q, 2));
        nxt
    }

    fn with_fixed_free_prime(&self, p: u128, min_e: u32, table: &PrimeTable) -> Self {
        let mut nxt = self.clone();
        nxt.fixed.insert(0, (p, min_e));
        nxt.free.retain(|&(q, _)| q != p);
        if p != 5 {
            nxt.v3_fixed += vp_sigma_prime_power(3, p, min_e, table);
            nxt.v5_fixed += vp_sigma_prime_power(5, p, min_e, table);
        }
        nxt.mod8_fixed = (nxt.mod8_fixed * Self::sigma_mod8_step(p, min_e)) % 8;
        nxt
    }

    fn with_inc_free_prime(&self, p: u128, new_e: u32) -> Self {
        let mut nxt = self.clone();
        for pair in &mut nxt.free {
            if pair.0 == p {
                pair.1 = new_e;
            }
        }
        nxt
    }

    fn with_forbid_v5(&self, w: u128) -> Self {
        let mut nxt = self.clone();
        nxt.forbid_v5.insert(0, w);
        nxt
    }

    fn with_v5_force(&self, w: u128, q_ps: &[u128]) -> Self {
        let mut nxt = self.clone();
        for pair in &mut nxt.free {
            if pair.0 == w {
                pair.1 = pair.1.max(4);
            }
        }
        let mut new_free: Vec<(u128, u32)> = q_ps.iter().map(|&q| (q, 2)).collect();
        new_free.extend(nxt.free);
        nxt.free = new_free;
        if !nxt.forced_v5.contains(&w) {
            nxt.forced_v5.push(w);
        }
        nxt
    }

    fn exact_lb(&self) -> BigRat {
        let mut r = BigRat::one();
        for &(p, e) in &self.fixed {
            let s = sigma_prime_power_big(p, e);
            let d = BigUint::from_u128(p).pow_u32(e);
            r = r.mul_raw(&s, &d);
        }
        for &(p, e) in &self.free {
            let s = sigma_prime_power_big(p, e);
            let d = BigUint::from_u128(p).pow_u32(e);
            r = r.mul_raw(&s, &d);
        }
        r
    }

    fn base_ub(&self) -> BigRat {
        let mut r = BigRat::one();
        for &(p, e) in &self.fixed {
            let s = sigma_prime_power_big(p, e);
            let d = BigUint::from_u128(p).pow_u32(e);
            r = r.mul_raw(&s, &d);
        }
        for &(p, _) in &self.free {
            r = r.mul_u128s_raw(p, p - 1);
        }
        r
    }

    fn minimal_n_lb(&self, rem_bounds: &[u128]) -> BigUint {
        let mut prod = BigUint::one();
        for &(p, e) in &self.fixed {
            prod = prod.mul(&BigUint::from_u128(p).pow_u32(e));
        }
        for &(p, e) in &self.free {
            prod = prod.mul(&BigUint::from_u128(p).pow_u32(e));
        }
        let mut rem_prod = BigUint::one();
        for &b in rem_bounds {
            rem_prod = rem_prod.mul(&BigUint::from_u128(b));
        }
        let rem_sq = rem_prod.mul(&rem_prod);
        prod = prod.mul(&rem_sq);
        let has_fourth = self.fixed.iter().any(|&(p, e)| p >= 11 && e >= 4)
            || self.free.iter().any(|&(p, e)| p >= 11 && e >= 4);
        if has_fourth {
            prod
        } else {
            prod.mul_u64(121)
        }
    }
}

fn smallest_unused_primes_from(
    known: &[u128],
    rem: usize,
    start: u128,
    table: &PrimeTable,
) -> Option<Vec<u128>> {
    let mut out = Vec::with_capacity(rem);
    let mut cand = if start % 2 == 0 { start + 1 } else { start };
    while out.len() < rem {
        let p = table.next_prime_ge_checked(cand as u64)? as u128;
        if !known.contains(&p) {
            out.push(p);
        }
        cand = p + 2;
    }
    Some(out)
}

fn smallest_divisor_odd(x: u128, table: &PrimeTable) -> u128 {
    for &p in &table.primes {
        let pu = p as u128;
        if pu * pu > x {
            break;
        }
        if x % pu == 0 {
            return pu;
        }
    }
    let mut d = 3u128;
    while d * d <= x {
        if x % d == 0 {
            return d;
        }
        d += 2;
    }
    x
}

fn collect_comp_witnesses(
    cur: u128,
    limit: u128,
    accept: &[u128],
    table: &PrimeTable,
) -> Vec<(u128, u128)> {
    let accept_set: BTreeSet<u128> = accept.iter().copied().collect();
    let mut wits = Vec::new();
    let mut x = cur;
    while x < limit {
        if !accept_set.contains(&x) {
            let d = smallest_divisor_odd(x, table);
            assert!(d >= 2 && d < x && x % d == 0, "Invalid witness for x={}", x);
            wits.push((x, d));
        }
        x += 2;
    }
    wits
}

static PRATT_CACHE: OnceLock<RwLock<HashMap<u128, LeanPratt>>> = OnceLock::new();
static SIGMA_FAC_CACHE: OnceLock<RwLock<HashMap<(u128, u32), Vec<u128>>>> = OnceLock::new();

fn build_pratt_cert(p: u128, table: &PrimeTable) -> LeanPratt {
    assert!(is_prime_u128(p), "Pratt requested for composite {}", p);
    if p <= 1000 {
        return LeanPratt::Small;
    }
    let cache = PRATT_CACHE.get_or_init(|| RwLock::new(HashMap::with_capacity(4096)));
    if let Ok(g) = cache.read() {
        if let Some(c) = g.get(&p) {
            return c.clone();
        }
    }
    let facs = factor_u128(p - 1, table);
    let mut witness = None;
    for a in 2..p {
        if pow_mod_u128(a, p - 1, p) != 1 {
            continue;
        }
        let ok = facs
            .iter()
            .all(|&(r, _)| pow_mod_u128(a, (p - 1) / r, p) != 1);
        if ok {
            witness = Some(a);
            break;
        }
    }
    let a = witness.expect("No primitive root found for prime");
    let sub_facs = facs
        .into_iter()
        .map(|(r, m)| (r, m, build_pratt_cert(r, table)))
        .collect();
    let res = LeanPratt::Pratt(a, sub_facs);
    if let Ok(mut g) = cache.write() {
        if g.len() < 100_000 {
            g.insert(p, res.clone());
        }
    }
    res
}

fn factor_sigma_ge5(p: u128, e: u32, table: &PrimeTable) -> Vec<u128> {
    let cache = SIGMA_FAC_CACHE.get_or_init(|| RwLock::new(HashMap::with_capacity(4096)));
    if let Ok(g) = cache.read() {
        if let Some(c) = g.get(&(p, e)) {
            return c.clone();
        }
    }
    let res = if let Some(s) = sigma_prime_power_u128(p, e) {
        factor_u128(s, table)
            .into_iter()
            .map(|(q, _)| q)
            .filter(|&q| q >= 5 && q != 3)
            .collect()
    } else {
        let mut rem = sigma_prime_power_big(p, e);
        while rem.div_rem_u64(3).1 == 0 {
            rem = rem.div_rem_u64(3).0;
        }
        let mut out = Vec::new();
        for &sp in &table.primes {
            if sp < 5 {
                continue;
            }
            if sp > 100_000 {
                break;
            }
            if rem.div_rem_u64(sp).1 == 0 {
                out.push(sp as u128);
                while rem.div_rem_u64(sp).1 == 0 {
                    rem = rem.div_rem_u64(sp).0;
                }
            }
        }
        if let Some(u) = rem.to_u128() {
            for (q, _) in factor_u128(u, table) {
                if q >= 5 {
                    out.push(q);
                }
            }
        }
        out
    };
    if let Ok(mut g) = cache.write() {
        if g.len() < 100_000 {
            g.insert((p, e), res.clone());
        }
    }
    res
}

fn try_mag_prune(
    st: &ExportState,
    mag_bound: Option<&BigUint>,
    table: &PrimeTable,
) -> Option<LeanCertTree> {
    let b = mag_bound?;
    if b.is_zero() || st.used() > st.target_omega {
        return None;
    }
    let rem = st.remaining_slots();
    let known = st.known();
    let rem_bounds = smallest_unused_primes_from(&known, rem, st.cursor, table)?;
    let lb = st.minimal_n_lb(&rem_bounds);
    if &lb > b {
        let wits = if let Some(&last) = rem_bounds.last() {
            let mut accept = known;
            accept.extend_from_slice(&rem_bounds);
            collect_comp_witnesses(st.cursor, last + 2, &accept, table)
        } else {
            Vec::new()
        };
        Some(LeanCertTree::MagPrune(rem_bounds, wits))
    } else {
        None
    }
}

fn emit_after_fix(
    st: &ExportState,
    p: u128,
    e: u32,
    new_factors: &[u128],
    mag_bound: Option<&BigUint>,
    table: &PrimeTable,
) -> LeanCertTree {
    if st.v3_fixed > 2 {
        return LeanCertTree::V3Overflow;
    }
    if st.v5_fixed > st.e5 - 1 {
        return LeanCertTree::V5Overflow;
    }
    if let Some(mp) = try_mag_prune(st, mag_bound, table) {
        return mp;
    }
    if new_factors.is_empty() {
        return build_cert(st, mag_bound, table);
    }
    let q = new_factors[0];
    let q_cert = build_pratt_cert(q, table);
    if st.used() == st.target_omega {
        return LeanCertTree::ForceOverflow(p, e, q, q_cert);
    }
    let st_next = st.with_forced_free(q);
    let child = emit_after_fix(&st_next, p, e, &new_factors[1..], mag_bound, table);
    LeanCertTree::ForceFactor(p, e, q, q_cert, Box::new(child))
}

fn try_order_refute(st: &ExportState, table: &PrimeTable) -> Option<LeanCertTree> {
    if st.used() != st.target_omega || st.free.is_empty() {
        return None;
    }
    let known = st.known();
    let mut s3 = Vec::with_capacity(known.len() + 1);
    s3.push(3u128);
    s3.extend_from_slice(&known);

    for &(p, _) in &st.free {
        let mut reasons: Vec<(u128, LeanOrderReason)> = Vec::new();
        let mut all_ok = true;
        for &q in &s3 {
            if q == p {
                reasons.push((q, LeanOrderReason::Self_));
                continue;
            }
            if q == 3 && st.v3_fixed == 2 {
                reasons.push((q, LeanOrderReason::V3Exhausted));
                continue;
            }
            if q == 5 && st.v5_fixed == st.e5 - 1 {
                reasons.push((q, LeanOrderReason::V5Exhausted));
                continue;
            }
            let ord = mult_order_prime_u128(p, q, table);
            if ord >= 2 && ord % 2 == 0 {
                let ord_facs = factor_u128(ord, table)
                    .into_iter()
                    .map(|(r, m)| (r, m, build_pratt_cert(r, table)))
                    .collect();
                reasons.push((q, LeanOrderReason::EvenPeriod(ord, ord_facs)));
                continue;
            }
            let (eff_ord, ord_facs) = if p % q == 1 {
                (q, Vec::new())
            } else {
                let facs = factor_u128(ord, table)
                    .into_iter()
                    .map(|(r, m)| (r, m, build_pratt_cert(r, table)))
                    .collect();
                (ord, facs)
            };
            let esc_opt = if eff_ord <= 25 {
                let exp_u32 = (eff_ord - 1) as u32;
                factor_sigma_ge5(p, exp_u32, table)
                    .into_iter()
                    .find(|&r| r >= 5 && r != p && !known.contains(&r))
            } else {
                table.primes.iter().take(5000).find_map(|&sp| {
                    let spu = sp as u128;
                    if spu < 5 || spu == p || known.contains(&spu) {
                        return None;
                    }
                    let divides = if p % spu == 1 {
                        eff_ord % spu == 0
                    } else {
                        pow_mod_u128(p, eff_ord, spu) == 1
                    };
                    if divides { Some(spu) } else { None }
                })
            };
            if let Some(esc) = esc_opt {
                let esc_cert = build_pratt_cert(esc, table);
                reasons.push((
                    q,
                    LeanOrderReason::OddOrderEscape(eff_ord, ord_facs, esc, esc_cert),
                ));
            } else {
                all_ok = false;
                break;
            }
        }
        if all_ok {
            return Some(LeanCertTree::OrderRefute(p, reasons));
        }
    }
    None
}

fn find_export_cap(st: &ExportState, base_ub: &BigRat, table: &PrimeTable) -> Option<u128> {
    let known = st.known();
    let rem = st.remaining_slots();
    let mut lo = st.cursor;
    let check_at = |lim: u128| -> bool {
        let Some(bounds) = smallest_unused_primes_from(&known, rem, lim, table) else {
            return false;
        };
        let mut r = base_ub.clone();
        for q in bounds {
            r = r.mul_u128s_raw(q, q - 1);
        }
        r.cmp_nine_fifths() != std::cmp::Ordering::Greater
    };
    if check_at(lo) {
        return Some(lo);
    }
    let mut hi = lo.saturating_mul(2).max(lo + 10);
    while !check_at(hi) {
        lo = hi;
        hi = hi.saturating_mul(2);
        if hi > 50_000_000 {
            return None;
        }
    }
    while lo + 1 < hi {
        let mid = lo + (hi - lo) / 2;
        if check_at(mid) {
            hi = mid;
        } else {
            lo = mid;
        }
    }
    Some(hi)
}

fn phi5_val_u128(x: u128) -> Option<u128> {
    let x2 = x.checked_mul(x)?;
    let x3 = x2.checked_mul(x)?;
    let x4 = x3.checked_mul(x)?;
    1u128
        .checked_add(x)?
        .checked_add(x2)?
        .checked_add(x3)?
        .checked_add(x4)
}

fn phi5_div5_u128(x: u128) -> Option<u128> {
    Some(phi5_val_u128(x)? / 5)
}

fn phi5_val_big(x: u128) -> BigUint {
    let bx = BigUint::from_u128(x);
    let mut acc = BigUint::one();
    let mut cur = bx.clone();
    acc = acc.add(&cur);
    cur = cur.mul(&bx);
    acc = acc.add(&cur);
    cur = cur.mul(&bx);
    acc = acc.add(&cur);
    cur = cur.mul(&bx);
    acc.add(&cur)
}

fn next_mod10_eq1(n: u128) -> u128 {
    let r = n % 10;
    if r <= 1 {
        n + (1 - r)
    } else {
        n + (11 - r)
    }
}

fn max_export_spawns() -> usize {
    static MAX: OnceLock<usize> = OnceLock::new();
    *MAX.get_or_init(|| {
        std::thread::available_parallelism()
            .map(|n| n.get().saturating_mul(2))
            .unwrap_or(16)
    })
}

static ACTIVE_EXPORT_SPAWNS: AtomicUsize = AtomicUsize::new(0);

fn par_pair<A: Send, B: Send>(fa: impl FnOnce() -> A + Send, fb: impl FnOnce() -> B + Send) -> (A, B) {
    let cur = ACTIVE_EXPORT_SPAWNS.load(Ordering::Relaxed);
    if cur < max_export_spawns() {
        ACTIVE_EXPORT_SPAWNS.fetch_add(1, Ordering::Relaxed);
        let res = std::thread::scope(|s| {
            let hb = s.spawn(fb);
            let a = fa();
            let b = hb.join().unwrap();
            (a, b)
        });
        ACTIVE_EXPORT_SPAWNS.fetch_sub(1, Ordering::Relaxed);
        res
    } else {
        (fa(), fb())
    }
}

fn split_best_free(
    st: &ExportState,
    mag_bound: Option<&BigUint>,
    table: &PrimeTable,
) -> LeanCertTree {
    let known = st.known();
    let rem = st.remaining_slots();
    let &(p_split, min_e) = if rem == 0 {
        st.free
            .iter()
            .min_by_key(|&&(p, me)| {
                let overflow_rank = if factor_sigma_ge5(p, me, table)
                    .iter()
                    .any(|q| !known.contains(q))
                {
                    0u8
                } else {
                    1u8
                };
                (overflow_rank, p.saturating_pow(me + 1))
            })
            .expect("split_best_free called with no free primes")
    } else {
        st.free
            .iter()
            .min_by_key(|&&(p, me)| p.saturating_pow(me + 1))
            .expect("split_best_free called with no free primes")
    };

    let st_fixed = st.with_fixed_free_prime(p_split, min_e, table);
    let known_fixed = st_fixed.known();
    let new_facs: Vec<u128> = factor_sigma_ge5(p_split, min_e, table)
        .into_iter()
        .filter(|q| !known_fixed.contains(q))
        .collect();
    let st_inc = st.with_inc_free_prime(p_split, min_e + 2);
    let (child_fixed, child_inc) = if rem >= 1 && st.target_omega >= 7 {
        par_pair(
            || emit_after_fix(&st_fixed, p_split, min_e, &new_facs, mag_bound, table),
            || build_cert(&st_inc, mag_bound, table),
        )
    } else {
        (
            emit_after_fix(&st_fixed, p_split, min_e, &new_facs, mag_bound, table),
            build_cert(&st_inc, mag_bound, table),
        )
    };

    LeanCertTree::SplitFree(p_split, Box::new(child_fixed), Box::new(child_inc))
}

fn find_export_cap_analytic(
    st: &ExportState,
    base_ub: &BigRat,
    table: &PrimeTable,
) -> Option<u128> {
    let known = st.known();
    let rem = st.remaining_slots();
    if rem == 1 {
        // Need 5 * base_ub.num * q <= 9 * base_ub.den * (q - 1)
        // <=> q * (9 * base_ub.den - 5 * base_ub.num) >= 9 * base_ub.den
        let lhs = base_ub.den.mul_u64(9);
        let rhs = base_ub.num.mul_u64(5);
        if lhs <= rhs {
            return None;
        }
        let diff = lhs.sub(&rhs);
        let (quot, r) = lhs.div_rem(&diff);
        let mut q_min = quot.to_u128()?;
        if !r.is_zero() {
            q_min = q_min.checked_add(1)?;
        }
        let cap = q_min.max(st.cursor);
        let check_at = |lim: u128| -> bool {
            let Some(bounds) = smallest_unused_primes_from(&known, 1, lim, table) else {
                return false;
            };
            let b = bounds[0];
            base_ub.mul_u128s_raw(b, b - 1).cmp_nine_fifths() != std::cmp::Ordering::Greater
        };
        if check_at(cap) {
            return Some(cap);
        }
    }
    find_export_cap(st, base_ub, table)
}

fn phi5_mod_prime(w: u128, q: u128) -> u128 {
    let m = w % q;
    let m2 = (m * m) % q;
    let m3 = (m2 * m) % q;
    let m4 = (m3 * m) % q;
    (1 + m + m2 + m3 + m4) % q
}

fn find_phi5_new_factors(
    w: u128,
    known: &[u128],
    need: usize,
    table: &PrimeTable,
) -> Vec<u128> {
    if w <= 50_000 {
        if let Some(phi5) = phi5_div5_u128(w) {
            let mut q_ps: Vec<u128> = factor_u128(phi5, table)
                .into_iter()
                .map(|(q, _)| q)
                .filter(|&q| q >= 7 && !known.contains(&q))
                .collect();
            q_ps.sort_unstable();
            q_ps.dedup();
            return q_ps;
        }
    }
    let mut out = Vec::new();
    for &sp in &table.primes {
        if sp < 7 {
            continue;
        }
        if sp > 100_000 {
            break;
        }
        let spu = sp as u128;
        if !known.contains(&spu) && phi5_mod_prime(w, spu) == 0 {
            out.push(spu);
            if out.len() >= need {
                break;
            }
        }
    }
    out
}

fn smallest_phi5_escape(x: u128, known: &[u128], table: &PrimeTable) -> Option<u128> {
    for &sp in &table.primes {
        if sp < 7 {
            continue;
        }
        if sp > 1000 {
            break;
        }
        let spu = sp as u128;
        if spu != x && !known.contains(&spu) && phi5_mod_prime(x, spu) == 0 {
            return Some(spu);
        }
    }
    if x <= 50_000 {
        let phi = phi5_div5_u128(x)?;
        if is_prime_u128(phi) {
            return if phi >= 7 && phi != x && !known.contains(&phi) {
                Some(phi)
            } else {
                None
            };
        }
        let mut facs: Vec<u128> = factor_u128(phi, table)
            .into_iter()
            .map(|(q, _)| q)
            .filter(|&q| q >= 7 && q != x && !known.contains(&q))
            .collect();
        facs.sort_unstable();
        return facs.into_iter().next();
    }
    if let Some(phi) = phi5_div5_u128(x) {
        if is_prime_u128(phi) {
            return if phi >= 7 && phi != x && !known.contains(&phi) {
                Some(phi)
            } else {
                None
            };
        }
    }
    for &sp in &table.primes {
        if sp <= 1000 {
            continue;
        }
        if sp > 100_000 {
            break;
        }
        let spu = sp as u128;
        if spu != x && !known.contains(&spu) && phi5_mod_prime(x, spu) == 0 {
            return Some(spu);
        }
    }
    None
}

fn par_build_cands(
    items: Vec<(u128, ExportState)>,
    mag_bound: Option<&BigUint>,
    table: &PrimeTable,
) -> Vec<(u128, LeanPratt, LeanCertTree)> {
    if items.len() <= 1 || ACTIVE_EXPORT_SPAWNS.load(Ordering::Relaxed) >= max_export_spawns() {
        return items
            .into_iter()
            .map(|(q, child_st)| {
                let cert = build_pratt_cert(q, table);
                let ch = build_cert(&child_st, mag_bound, table);
                (q, cert, ch)
            })
            .collect();
    }
    let workers = (max_export_spawns() - ACTIVE_EXPORT_SPAWNS.load(Ordering::Relaxed))
        .min(items.len())
        .max(1);
    ACTIVE_EXPORT_SPAWNS.fetch_add(workers, Ordering::Relaxed);
    let next = AtomicUsize::new(0);
    let slots: Vec<std::sync::Mutex<Option<(u128, LeanPratt, LeanCertTree)>>> =
        (0..items.len()).map(|_| std::sync::Mutex::new(None)).collect();
    std::thread::scope(|s| {
        for _ in 0..workers {
            s.spawn(|| loop {
                let idx = next.fetch_add(1, Ordering::Relaxed);
                if idx >= items.len() {
                    break;
                }
                let (q, ref child_st) = items[idx];
                let cert = build_pratt_cert(q, table);
                let ch = build_cert(child_st, mag_bound, table);
                *slots[idx].lock().unwrap() = Some((q, cert, ch));
            });
        }
    });
    ACTIVE_EXPORT_SPAWNS.fetch_sub(workers, Ordering::Relaxed);
    slots
        .into_iter()
        .map(|m| m.into_inner().unwrap().unwrap())
        .collect()
}

fn build_cert(
    st: &ExportState,
    mag_bound: Option<&BigUint>,
    table: &PrimeTable,
) -> LeanCertTree {
    if st.v3_fixed > 2 {
        return LeanCertTree::V3Overflow;
    }
    if st.v5_fixed > st.e5 - 1 {
        return LeanCertTree::V5Overflow;
    }
    if let Some(mp) = try_mag_prune(st, mag_bound, table) {
        return mp;
    }
    let rem = st.remaining_slots();
    if rem == 0 {
        if st.v3_fixed < 2 && st.free.iter().all(|&(p, _)| p % 3 != 1) {
            return LeanCertTree::V3Missing;
        }
        if st.v5_fixed < st.e5 - 1
            && st
                .free
                .iter()
                .all(|&(p, _)| p % 5 != 1 || st.forbid_v5.contains(&p))
        {
            return LeanCertTree::V5Missing;
        }
        if st.mod8_fixed % 4 != 1 && st.free.iter().all(|&(p, _)| p % 4 != 1) {
            return LeanCertTree::Mod4Prune;
        }
        if st.mod8_fixed != 5 && st.free.iter().all(|&(p, _)| p % 8 == 7) {
            return LeanCertTree::Mod8Prune;
        }
    }

    let lb = st.exact_lb();
    let lb_cmp = lb.cmp_nine_fifths();
    if lb_cmp == std::cmp::Ordering::Greater
        || (lb_cmp == std::cmp::Ordering::Equal && rem > 0)
    {
        return LeanCertTree::LbPrune;
    }

    let known = st.known();
    let base_ub = st.base_ub();

    if rem == 1 && !known.contains(&st.cursor) {
        let ub_cur = base_ub.mul_u128s_raw(st.cursor, st.cursor - 1);
        if ub_cur.cmp_nine_fifths() != std::cmp::Ordering::Greater {
            return LeanCertTree::UbPrune(vec![st.cursor], Vec::new());
        }
    }

    let rem_bounds = smallest_unused_primes_from(&known, rem, st.cursor, table)
        .expect("PrimeTable exhausted in build_cert");
    let mut ub = base_ub.clone();
    for &b in &rem_bounds {
        ub = ub.mul_u128s_raw(b, b - 1);
    }
    let ub_cmp = ub.cmp_nine_fifths();
    let strict_ub_ok = if st.free.is_empty() && rem_bounds.is_empty() {
        ub_cmp == std::cmp::Ordering::Less
    } else {
        ub_cmp != std::cmp::Ordering::Greater
    };
    if strict_ub_ok {
        let wits = if let Some(&last) = rem_bounds.last() {
            let mut accept = known.clone();
            accept.extend_from_slice(&rem_bounds);
            collect_comp_witnesses(st.cursor, last + 2, &accept, table)
        } else {
            Vec::new()
        };
        return LeanCertTree::UbPrune(rem_bounds, wits);
    }

    if rem == 0 {
        if let Some(tree) = try_order_refute(st, table) {
            return tree;
        }
        return split_best_free(st, mag_bound, table);
    }

    // Tighter lower bound cursor bump for rem == 1:
    // If lb < 9/5, any remaining odd prime r must satisfy 5 * lb.num < (9 * lb.den - 5 * lb.num) * r.
    if rem == 1 && lb_cmp == std::cmp::Ordering::Less && base_ub.cmp_nine_fifths() == std::cmp::Ordering::Less {
        let five_num = lb.num.mul_u64(5);
        let nine_den = lb.den.mul_u64(9);
        if nine_den > five_num {
            let diff = nine_den.sub(&five_num);
            let (q, _) = five_num.div_rem(&diff);
            if let Some(q_u128) = q.to_u128() {
                let mut new_cur = q_u128.saturating_add(2);
                if new_cur % 2 == 0 {
                    new_cur -= 1;
                }
                if new_cur > st.cursor && new_cur % 2 == 1 {
                    let bumped = ExportState {
                        cursor: new_cur,
                        ..st.clone()
                    };
                    return LeanCertTree::LbCursorBump(
                        new_cur,
                        Box::new(build_cert(&bumped, mag_bound, table)),
                    );
                }
            }
        }
    }

    // Phi_5(w)/5 branching when rem == 1 and v5_fixed < e5 - 1
    let mut unknown_must_be_5witness = false;
    if rem == 1 && st.v5_fixed < st.e5 - 1 {
        let any_forced_v5 = st
            .forced_v5
            .iter()
            .any(|fw| st.free.iter().any(|&(p, _)| p == *fw));
        if !any_forced_v5 {
            let eligible_w = st
                .free
                .iter()
                .find(|&&(w, _)| w % 5 == 1 && !st.forbid_v5.contains(&w))
                .map(|&(w, _)| w);
            if let Some(w) = eligible_w {
                let need = rem + 1;
                let q_ps = find_phi5_new_factors(w, &known, need, table);
                if !q_ps.is_empty() {
                    let qs: Vec<(u128, LeanPratt)> = q_ps
                        .iter()
                        .map(|&q| (q, build_pratt_cert(q, table)))
                        .collect();
                    let st_forbid = st.with_forbid_v5(w);
                    if st.used() + qs.len() > st.target_omega {
                        let child_forbid = build_cert(&st_forbid, mag_bound, table);
                        return LeanCertTree::V5SplitOverflow(w, qs, Box::new(child_forbid));
                    } else {
                        let st_force = st.with_v5_force(w, &q_ps);
                        let (child_force, child_forbid) = par_pair(
                            || build_cert(&st_force, mag_bound, table),
                            || build_cert(&st_forbid, mag_bound, table),
                        );
                        return LeanCertTree::V5SplitForce(
                            w,
                            qs,
                            Box::new(child_force),
                            Box::new(child_forbid),
                        );
                    }
                }
            } else {
                unknown_must_be_5witness = true;
            }
        }
    }

    if unknown_must_be_5witness {
        if base_ub.cmp_nine_fifths() != std::cmp::Ordering::Less {
            if !st.free.is_empty() {
                return split_best_free(st, mag_bound, table);
            }
        } else if let Some(cap) = find_export_cap_analytic(st, &base_ub, table) {
            let has_small_free = st.free.iter().any(|&(_, me)| me <= 6);
            if cap.saturating_sub(st.cursor) <= 2_000 || st.free.is_empty() || !has_small_free {
                let start5 = next_mod10_eq1(st.cursor);
                let mut cands_p = Vec::new();
                let mut wits = Vec::new();
                let mut cur = start5;
                while cur < cap {
                    if !known.contains(&cur) {
                        if is_prime_u128(cur) {
                            if let Some(esc) = smallest_phi5_escape(cur, &known, table) {
                                wits.push(LeanWitness5::Esc(esc, build_pratt_cert(esc, table)));
                            } else {
                                cands_p.push(cur);
                            }
                        } else {
                            wits.push(LeanWitness5::Comp(smallest_divisor_odd(cur, table)));
                        }
                    }
                    cur += 10;
                }
                let items: Vec<(u128, ExportState)> = cands_p
                    .into_iter()
                    .map(|q| {
                        let mut child_st = st.with_forced_free(q);
                        child_st.cursor = q + 2;
                        (q, child_st)
                    })
                    .collect();
                let mut tail_st = st.clone();
                tail_st.cursor = if cap % 2 == 0 { cap + 1 } else { cap };
                let (cands, tail_ub) = par_pair(
                    || par_build_cands(items, mag_bound, table),
                    || build_cert(&tail_st, mag_bound, table),
                );
                return LeanCertTree::BranchPrime5(cap, cands, wits, Box::new(tail_ub));
            }
        }
        if !st.free.is_empty() {
            return split_best_free(st, mag_bound, table);
        }
    }

    // Decide between splitting a free prime and branching on next prime in [cursor, cap).
    let need_free_split = match base_ub.cmp_nine_fifths() {
        std::cmp::Ordering::Greater | std::cmp::Ordering::Equal => !st.free.is_empty(),
        std::cmp::Ordering::Less => {
            let has_small = st.free.iter().any(|&(_, me)| me <= 6);
            if has_small {
                let lim = st.cursor + 1_200;
                let cap_bounds = smallest_unused_primes_from(&known, rem, lim, table)
                    .expect("PrimeTable exhausted");
                let mut ub_lim = base_ub.clone();
                for q in cap_bounds {
                    ub_lim = ub_lim.mul_u128s_raw(q, q - 1);
                }
                ub_lim.cmp_nine_fifths() == std::cmp::Ordering::Greater
            } else {
                false
            }
        }
    };

    if need_free_split {
        return split_best_free(st, mag_bound, table);
    }

    let Some(cap) = find_export_cap_analytic(st, &base_ub, table) else {
        return split_best_free(st, mag_bound, table);
    };

    let mut cands_p = Vec::new();
    let mut c = st.cursor;
    while c < cap {
        let p = table.next_prime_ge_checked(c as u64).unwrap() as u128;
        if p >= cap {
            break;
        }
        if !known.contains(&p) {
            cands_p.push(p);
        }
        c = p + 2;
    }

    let mut accept = known;
    accept.extend_from_slice(&cands_p);
    let wits = collect_comp_witnesses(st.cursor, cap, &accept, table);

    let items: Vec<(u128, ExportState)> = cands_p
        .into_iter()
        .map(|q| {
            let mut child_st = st.with_forced_free(q);
            child_st.cursor = q + 2;
            (q, child_st)
        })
        .collect();
    let mut tail_st = st.clone();
    tail_st.cursor = if cap % 2 == 0 { cap + 1 } else { cap };
    let (cands, tail_ub) = par_pair(
        || par_build_cands(items, mag_bound, table),
        || build_cert(&tail_st, mag_bound, table),
    );

    LeanCertTree::BranchPrime(cap, cands, wits, Box::new(tail_ub))
}

pub fn build_root_cert_bound(
    target_omega: usize,
    e5: u32,
    mag_bound: Option<&BigUint>,
    table: &PrimeTable,
) -> LeanCertTree {
    let mod8 = ExportState::sigma_mod8_step(5, e5);
    let st = ExportState {
        target_omega,
        fixed: vec![(5, e5)],
        free: Vec::new(),
        cursor: 7,
        e5,
        v3_fixed: 0,
        v5_fixed: 0,
        mod8_fixed: mod8,
        forbid_v5: Vec::new(),
        forced_v5: Vec::new(),
    };
    if let Some(mp) = try_mag_prune(&st, mag_bound, table) {
        return mp;
    }
    let facs = factor_sigma_ge5(5, e5, table);
    emit_after_fix(&st, 5, e5, &facs, mag_bound, table)
}

pub fn build_root_cert(target_omega: usize, e5: u32, table: &PrimeTable) -> LeanCertTree {
    build_root_cert_bound(target_omega, e5, None, table)
}

fn pow_mod_nat(base: u128, exp: u128, m: u128) -> u128 {
    crate::arith::pow_mod_u128(base, exp, m)
}

fn check_pratt_facs_mirror(
    p: u128,
    a: u128,
    facs: &[(u128, u32, LeanPratt)],
    target: u128,
) -> bool {
    let mut prod = 1u128;
    for (r, m, rc) in facs {
        if *r < 2 || *m < 1 || !check_pratt_mirror(*r, rc) || pow_mod_nat(a, target / *r, p) == 1
        {
            return false;
        }
        prod = prod.saturating_mul(r.saturating_pow(*m));
    }
    prod == target
}

fn check_pratt_mirror(p: u128, cert: &LeanPratt) -> bool {
    match cert {
        LeanPratt::Small => is_prime_u128(p),
        LeanPratt::Pratt(a, facs) => {
            p >= 2
                && *a >= 1
                && *a < p
                && pow_mod_nat(*a, p - 1, p) == 1
                && check_pratt_facs_mirror(p, *a, facs, p - 1)
        }
    }
}

fn check_range_comp_mirror(
    mut cur: u128,
    limit: u128,
    accept: &[u128],
    wits: &[(u128, u128)],
) -> bool {
    let mut idx = 0usize;
    while cur < limit {
        if !accept.contains(&cur) {
            if idx >= wits.len() {
                return false;
            }
            let (wx, wd) = wits[idx];
            if wx != cur || wd < 2 || wd >= wx || wx % wd != 0 {
                return false;
            }
            idx += 1;
        }
        cur += 2;
    }
    true
}

fn check_range5_mirror(
    mut cur: u128,
    limit: u128,
    known: &[u128],
    accept: &[u128],
    wits: &[LeanWitness5],
) -> bool {
    let mut idx = 0usize;
    while cur < limit {
        if !accept.contains(&cur) {
            if idx >= wits.len() {
                return false;
            }
            match &wits[idx] {
                LeanWitness5::Comp(wd) => {
                    if *wd < 2 || *wd >= cur || cur % *wd != 0 {
                        return false;
                    }
                }
                LeanWitness5::Esc(q, cert) => {
                    if *q < 7
                        || *q == cur
                        || known.contains(q)
                        || !check_pratt_mirror(*q, cert)
                        || !phi5_val_big(cur).div_rem(&BigUint::from_u128(*q)).1.is_zero()
                    {
                        return false;
                    }
                }
            }
            idx += 1;
        }
        cur += 10;
    }
    true
}

fn check_cert_mirror(st: &ExportState, tree: &LeanCertTree, table: &PrimeTable) -> bool {
    check_cert_mirror_bound(st, tree, None, table)
}

fn check_cert_mirror_bound(
    st: &ExportState,
    tree: &LeanCertTree,
    bound: Option<&BigUint>,
    table: &PrimeTable,
) -> bool {
    match tree {
        LeanCertTree::MagPrune(rem_bounds, wits) => {
            let Some(b) = bound else {
                return false;
            };
            if b.is_zero() || st.used() > st.target_omega {
                return false;
            }
            let rem = st.target_omega - st.used();
            let known = st.known();
            if rem_bounds.len() != rem
                || !rem_bounds.windows(2).all(|w| w[0] < w[1])
                || !rem_bounds.iter().all(|&rb| rb >= st.cursor && !known.contains(&rb))
            {
                return false;
            }
            if let Some(&last) = rem_bounds.last() {
                let mut acc = known;
                acc.extend_from_slice(rem_bounds);
                if !check_range_comp_mirror(st.cursor, last + 2, &acc, wits) {
                    return false;
                }
            }
            st.minimal_n_lb(rem_bounds) > *b
        }
        LeanCertTree::UbPrune(rem_bounds, wits) => {
            if st.used() > st.target_omega {
                return false;
            }
            let rem = st.target_omega - st.used();
            let known = st.known();
            if rem_bounds.len() != rem {
                return false;
            }
            if !rem_bounds.windows(2).all(|w| w[0] < w[1]) {
                return false;
            }
            if !rem_bounds
                .iter()
                .all(|&b| b >= st.cursor && !known.contains(&b))
            {
                return false;
            }
            if let Some(&last) = rem_bounds.last() {
                let mut acc = known.clone();
                acc.extend_from_slice(rem_bounds);
                if !check_range_comp_mirror(st.cursor, last + 2, &acc, wits) {
                    return false;
                }
            }
            let mut ub = st.base_ub();
            for &b in rem_bounds {
                ub = ub.mul_u128s_raw(b, b - 1);
            }
            if st.free.is_empty() && rem_bounds.is_empty() {
                ub.cmp_nine_fifths() == std::cmp::Ordering::Less
            } else {
                ub.cmp_nine_fifths() != std::cmp::Ordering::Greater
            }
        }
        LeanCertTree::LbPrune => {
            if st.used() > st.target_omega {
                return false;
            }
            let rem = st.target_omega - st.used();
            let c = st.exact_lb().cmp_nine_fifths();
            c == std::cmp::Ordering::Greater || (c == std::cmp::Ordering::Equal && rem > 0)
        }
        LeanCertTree::V3Overflow => st.v3_fixed > 2,
        LeanCertTree::V3Missing => {
            st.used() == st.target_omega
                && st.v3_fixed < 2
                && st.free.iter().all(|&(p, _)| p % 3 != 1)
        }
        LeanCertTree::V5Overflow => st.v5_fixed > st.e5 - 1,
        LeanCertTree::V5Missing => {
            st.used() == st.target_omega
                && st.v5_fixed < st.e5 - 1
                && st
                    .free
                    .iter()
                    .all(|&(p, _)| p % 5 != 1 || st.forbid_v5.contains(&p))
        }
        LeanCertTree::Mod4Prune => {
            st.used() == st.target_omega
                && st.mod8_fixed % 4 != 1
                && st.free.iter().all(|&(p, _)| p % 4 != 1)
        }
        LeanCertTree::Mod8Prune => {
            st.used() == st.target_omega
                && st.mod8_fixed != 5
                && st.free.iter().all(|&(p, _)| p % 8 == 7)
        }
        LeanCertTree::ForceOverflow(p, e, q, cert) => {
            let known = st.known();
            st.used() == st.target_omega
                && st.fixed.contains(&(*p, *e))
                && *q >= 5
                && *q != 3
                && !known.contains(q)
                && check_pratt_mirror(*q, cert)
                && (sigma_prime_power_big(*p, *e).div_rem(&BigUint::from_u128(*q)).1.is_zero())
        }
        LeanCertTree::ForceFactor(p, e, q, cert, child) => {
            if st.used() >= st.target_omega {
                return false;
            }
            let known = st.known();
            st.fixed.contains(&(*p, *e))
                && *q >= 5
                && *q != 3
                && !known.contains(q)
                && check_pratt_mirror(*q, cert)
                && (sigma_prime_power_big(*p, *e).div_rem(&BigUint::from_u128(*q)).1.is_zero())
                && check_cert_mirror_bound(&st.with_forced_free(*q), child, bound, table)
        }
        LeanCertTree::OrderRefute(p, reasons) => {
            if st.used() != st.target_omega || !st.free.iter().any(|&(q, _)| q == *p) {
                return false;
            }
            let known = st.known();
            let mut s3 = vec![3u128];
            s3.extend_from_slice(&known);
            s3.iter().all(|&q| {
                reasons.iter().any(|(rq, reason)| {
                    *rq == q
                        && match reason {
                            LeanOrderReason::Self_ => q == *p,
                            LeanOrderReason::V3Exhausted => q == 3 && st.v3_fixed == 2,
                            LeanOrderReason::V5Exhausted => q == 5 && st.v5_fixed == st.e5 - 1,
                            LeanOrderReason::EvenPeriod(per, facs) => {
                                q >= 2
                                    && *per >= 2
                                    && *per % 2 == 0
                                    && pow_mod_nat(*p, *per, q) == 1
                                    && check_pratt_facs_mirror(q, *p, facs, *per)
                            }
                            LeanOrderReason::OddOrderEscape(ord, ord_facs, esc, cert) => {
                                *ord >= 3
                                    && *ord % 2 == 1
                                    && pow_mod_nat(*p, *ord, q) == 1
                                    && (if *p % q == 1 {
                                        *ord == q
                                    } else {
                                        check_pratt_facs_mirror(q, *p, ord_facs, *ord)
                                    })
                                    && *esc >= 5
                                    && *esc != *p
                                    && !known.contains(esc)
                                    && check_pratt_mirror(*esc, cert)
                                    && (if *p % *esc == 1 {
                                        *ord % *esc == 0
                                    } else {
                                        pow_mod_nat(*p, *ord, *esc) == 1
                                    })
                            }
                        }
                })
            })
        }
        LeanCertTree::SplitFree(p, cf, ci) => {
            let Some(&(_, min_e)) = st.free.iter().find(|&&(q, _)| q == *p) else {
                return false;
            };
            let st_f = st.with_fixed_free_prime(*p, min_e, table);
            let st_i = st.with_inc_free_prime(*p, min_e + 2);
            check_cert_mirror_bound(&st_f, cf, bound, table)
                && check_cert_mirror_bound(&st_i, ci, bound, table)
        }
        LeanCertTree::BranchPrime(cap, cands, wits, tail) => {
            if st.cursor % 2 != 1 || *cap < st.cursor {
                return false;
            }
            let known = st.known();
            let cand_ps: Vec<u128> = cands.iter().map(|(q, _, _)| *q).collect();
            if !cand_ps.windows(2).all(|w| w[0] < w[1]) {
                return false;
            }
            if !cand_ps
                .iter()
                .all(|&q| st.cursor <= q && q < *cap && !known.contains(&q))
            {
                return false;
            }
            let mut acc = known;
            acc.extend_from_slice(&cand_ps);
            if !check_range_comp_mirror(st.cursor, *cap, &acc, wits) {
                return false;
            }
            for (q, cert, ch) in cands {
                if !check_pratt_mirror(*q, cert) {
                    return false;
                }
                let mut cs = st.with_forced_free(*q);
                cs.cursor = *q + 2;
                if !check_cert_mirror_bound(&cs, ch, bound, table) {
                    return false;
                }
            }
            let mut ts = st.clone();
            ts.cursor = if *cap % 2 == 0 { *cap + 1 } else { *cap };
            check_cert_mirror_bound(&ts, tail, bound, table)
        }
        LeanCertTree::V5SplitOverflow(w, qs, child_forbid) => {
            let known = st.known();
            let q_ps: Vec<u128> = qs.iter().map(|(q, _)| *q).collect();
            let phi_w = phi5_val_big(*w);
            st.free.iter().any(|&(p, _)| p == *w)
                && *w % 5 == 1
                && q_ps.windows(2).all(|ww| ww[0] < ww[1])
                && qs.iter().all(|(q, cert)| {
                    *q >= 7
                        && !known.contains(q)
                        && check_pratt_mirror(*q, cert)
                        && phi_w.div_rem(&BigUint::from_u128(*q)).1.is_zero()
                })
                && st.used() + qs.len() > st.target_omega
                && check_cert_mirror_bound(&st.with_forbid_v5(*w), child_forbid, bound, table)
        }
        LeanCertTree::V5SplitForce(w, qs, child_force, child_forbid) => {
            if !st.free.iter().any(|&(p, _)| p == *w) {
                return false;
            }
            let known = st.known();
            let q_ps: Vec<u128> = qs.iter().map(|(q, _)| *q).collect();
            let phi_w = phi5_val_big(*w);
            *w % 5 == 1
                && q_ps.windows(2).all(|ww| ww[0] < ww[1])
                && qs.iter().all(|(q, cert)| {
                    *q >= 7
                        && !known.contains(q)
                        && check_pratt_mirror(*q, cert)
                        && phi_w.div_rem(&BigUint::from_u128(*q)).1.is_zero()
                })
                && st.used() + qs.len() <= st.target_omega
                && check_cert_mirror_bound(&st.with_v5_force(*w, &q_ps), child_force, bound, table)
                && check_cert_mirror_bound(&st.with_forbid_v5(*w), child_forbid, bound, table)
        }
        LeanCertTree::LbCursorBump(new_cur, child) => {
            if st.used() + 1 != st.target_omega
                || *new_cur < st.cursor
                || *new_cur % 2 != 1
            {
                return false;
            }
            let lb = st.exact_lb();
            if lb.cmp_nine_fifths() != std::cmp::Ordering::Less {
                return false;
            }
            let diff = lb.den.mul_u64(9).sub(&lb.num.mul_u64(5));
            let lhs = BigUint::from_u128(*new_cur - 2).mul(&diff);
            let rhs = lb.num.mul_u64(5);
            if lhs > rhs {
                return false;
            }
            let mut cs = st.clone();
            cs.cursor = *new_cur;
            check_cert_mirror_bound(&cs, child, bound, table)
        }
        LeanCertTree::BranchPrime5(cap, cands, wits, tail) => {
            if st.used() + 1 != st.target_omega
                || st.v5_fixed >= st.e5 - 1
                || !st
                    .free
                    .iter()
                    .all(|&(p, _)| p % 5 != 1 || st.forbid_v5.contains(&p))
                || st.cursor % 2 != 1
                || *cap < st.cursor
            {
                return false;
            }
            let known = st.known();
            let cand_ps: Vec<u128> = cands.iter().map(|(q, _, _)| *q).collect();
            if !cand_ps.windows(2).all(|w| w[0] < w[1]) {
                return false;
            }
            if !cand_ps
                .iter()
                .all(|&q| st.cursor <= q && q < *cap && !known.contains(&q))
            {
                return false;
            }
            let mut acc = known.clone();
            acc.extend_from_slice(&cand_ps);
            if !check_range5_mirror(next_mod10_eq1(st.cursor), *cap, &known, &acc, wits) {
                return false;
            }
            for (q, cert, ch) in cands {
                if !check_pratt_mirror(*q, cert) {
                    return false;
                }
                let mut cs = st.with_forced_free(*q);
                cs.cursor = *q + 2;
                if !check_cert_mirror_bound(&cs, ch, bound, table) {
                    return false;
                }
            }
            let mut ts = st.clone();
            ts.cursor = if *cap % 2 == 0 { *cap + 1 } else { *cap };
            check_cert_mirror_bound(&ts, tail, bound, table)
        }
    }
}

fn write_pratt<W: Write>(w: &mut W, c: &LeanPratt) -> std::io::Result<()> {
    match c {
        LeanPratt::Small => write!(w, ".small"),
        LeanPratt::Pratt(a, facs) => {
            write!(w, "(.pratt {} [", a)?;
            for (i, (r, m, rc)) in facs.iter().enumerate() {
                if i > 0 {
                    write!(w, ", ")?;
                }
                write!(w, "({}, {}, ", r, m)?;
                write_pratt(w, rc)?;
                write!(w, ")")?;
            }
            write!(w, "])")
        }
    }
}

fn write_pratt_facs_list<W: Write>(w: &mut W, facs: &[(u128, u32, LeanPratt)]) -> std::io::Result<()> {
    write!(w, "[")?;
    for (i, (r, m, rc)) in facs.iter().enumerate() {
        if i > 0 {
            write!(w, ", ")?;
        }
        write!(w, "({}, {}, ", r, m)?;
        write_pratt(w, rc)?;
        write!(w, ")")?;
    }
    write!(w, "]")
}

fn write_order_reason<W: Write>(w: &mut W, r: &LeanOrderReason) -> std::io::Result<()> {
    match r {
        LeanOrderReason::Self_ => write!(w, ".self"),
        LeanOrderReason::V3Exhausted => write!(w, ".v3Exhausted"),
        LeanOrderReason::V5Exhausted => write!(w, ".v5Exhausted"),
        LeanOrderReason::EvenPeriod(per, facs) => {
            write!(w, "(.evenPeriod {} ", per)?;
            write_pratt_facs_list(w, facs)?;
            write!(w, ")")
        }
        LeanOrderReason::OddOrderEscape(ord, facs, esc, cert) => {
            write!(w, "(.oddOrderEscape {} ", ord)?;
            write_pratt_facs_list(w, facs)?;
            write!(w, " {} ", esc)?;
            write_pratt(w, cert)?;
            write!(w, ")")
        }
    }
}

fn write_nat_list<W: Write>(w: &mut W, xs: &[u128]) -> std::io::Result<()> {
    write!(w, "[")?;
    for (i, x) in xs.iter().enumerate() {
        if i > 0 {
            write!(w, ", ")?;
        }
        write!(w, "{}", x)?;
    }
    write!(w, "]")
}

fn write_pair_list<W: Write>(w: &mut W, xs: &[(u128, u128)]) -> std::io::Result<()> {
    write!(w, "[")?;
    for (i, (a, b)) in xs.iter().enumerate() {
        if i > 0 {
            write!(w, ", ")?;
        }
        write!(w, "({}, {})", a, b)?;
    }
    write!(w, "]")
}

fn write_witness5<W: Write>(w: &mut W, wit: &LeanWitness5) -> std::io::Result<()> {
    match wit {
        LeanWitness5::Comp(d) => write!(w, "(.comp {})", d),
        LeanWitness5::Esc(q, cert) => {
            write!(w, "(.esc {} ", q)?;
            write_pratt(w, cert)?;
            write!(w, ")")
        }
    }
}

fn write_witness5_list<W: Write>(w: &mut W, xs: &[LeanWitness5]) -> std::io::Result<()> {
    write!(w, "[")?;
    for (i, wit) in xs.iter().enumerate() {
        if i > 0 {
            write!(w, ", ")?;
        }
        write_witness5(w, wit)?;
    }
    write!(w, "]")
}

fn write_pratt_pair_list<W: Write>(w: &mut W, xs: &[(u128, LeanPratt)]) -> std::io::Result<()> {
    write!(w, "[")?;
    for (i, (q, cert)) in xs.iter().enumerate() {
        if i > 0 {
            write!(w, ", ")?;
        }
        write!(w, "({}, ", q)?;
        write_pratt(w, cert)?;
        write!(w, ")")?;
    }
    write!(w, "]")
}

fn write_tree<W: Write>(w: &mut W, t: &LeanCertTree) -> std::io::Result<()> {
    match t {
        LeanCertTree::UbPrune(rb, wits) => {
            write!(w, "(.ubPrune ")?;
            write_nat_list(w, rb)?;
            write!(w, " ")?;
            write_pair_list(w, wits)?;
            write!(w, ")")
        }
        LeanCertTree::LbPrune => write!(w, ".lbPrune"),
        LeanCertTree::V3Overflow => write!(w, ".v3Overflow"),
        LeanCertTree::V3Missing => write!(w, ".v3Missing"),
        LeanCertTree::V5Overflow => write!(w, ".v5Overflow"),
        LeanCertTree::V5Missing => write!(w, ".v5Missing"),
        LeanCertTree::Mod4Prune => write!(w, ".mod4Prune"),
        LeanCertTree::Mod8Prune => write!(w, ".mod8Prune"),
        LeanCertTree::ForceOverflow(p, e, q, cert) => {
            write!(w, "(.forceOverflow {} {} {} ", p, e, q)?;
            write_pratt(w, cert)?;
            write!(w, ")")
        }
        LeanCertTree::ForceFactor(p, e, q, cert, ch) => {
            write!(w, "(.forceFactor {} {} {} ", p, e, q)?;
            write_pratt(w, cert)?;
            write!(w, " ")?;
            write_tree(w, ch)?;
            write!(w, ")")
        }
        LeanCertTree::OrderRefute(p, reasons) => {
            write!(w, "(.orderRefute {} [", p)?;
            for (i, (q, rs)) in reasons.iter().enumerate() {
                if i > 0 {
                    write!(w, ", ")?;
                }
                write!(w, "({}, ", q)?;
                write_order_reason(w, rs)?;
                write!(w, ")")?;
            }
            write!(w, "])")
        }
        LeanCertTree::SplitFree(p, cf, ci) => {
            write!(w, "(.splitFree {} ", p)?;
            write_tree(w, cf)?;
            write!(w, " ")?;
            write_tree(w, ci)?;
            write!(w, ")")
        }
        LeanCertTree::BranchPrime(cap, cands, wits, tail) => {
            write!(w, "(.branchPrime {} [", cap)?;
            for (i, (q, cert, ch)) in cands.iter().enumerate() {
                if i > 0 {
                    write!(w, ", ")?;
                }
                write!(w, "({}, ", q)?;
                write_pratt(w, cert)?;
                write!(w, ", ")?;
                write_tree(w, ch)?;
                write!(w, ")")?;
            }
            write!(w, "] ")?;
            write_pair_list(w, wits)?;
            write!(w, " ")?;
            write_tree(w, tail)?;
            write!(w, ")")
        }
        LeanCertTree::V5SplitOverflow(w_p, qs, child_forbid) => {
            write!(w, "(.v5SplitOverflow {} ", w_p)?;
            write_pratt_pair_list(w, qs)?;
            write!(w, " ")?;
            write_tree(w, child_forbid)?;
            write!(w, ")")
        }
        LeanCertTree::V5SplitForce(w_p, qs, child_force, child_forbid) => {
            write!(w, "(.v5SplitForce {} ", w_p)?;
            write_pratt_pair_list(w, qs)?;
            write!(w, " ")?;
            write_tree(w, child_force)?;
            write!(w, " ")?;
            write_tree(w, child_forbid)?;
            write!(w, ")")
        }
        LeanCertTree::LbCursorBump(new_cur, child) => {
            write!(w, "(.lbCursorBump {} ", new_cur)?;
            write_tree(w, child)?;
            write!(w, ")")
        }
        LeanCertTree::BranchPrime5(cap, cands, wits, tail) => {
            write!(w, "(.branchPrime5 {} [", cap)?;
            for (i, (q, cert, ch)) in cands.iter().enumerate() {
                if i > 0 {
                    write!(w, ", ")?;
                }
                write!(w, "({}, ", q)?;
                write_pratt(w, cert)?;
                write!(w, ", ")?;
                write_tree(w, ch)?;
                write!(w, ")")?;
            }
            write!(w, "] ")?;
            write_witness5_list(w, wits)?;
            write!(w, " ")?;
            write_tree(w, tail)?;
            write!(w, ")")
        }
        LeanCertTree::MagPrune(rb, wits) => {
            write!(w, "(.magPrune ")?;
            write_nat_list(w, rb)?;
            write!(w, " ")?;
            write_pair_list(w, wits)?;
            write!(w, ")")
        }
    }
}

pub fn export_lean_certificate(target_omega: usize, out_path: &str, table: &PrimeTable) -> usize {
    let t0 = Instant::now();
    assert!(target_omega >= 2);
    let max_e5 = 1 + (target_omega - 1) * (target_omega - 2);
    let e5_list: Vec<u32> = (2..=max_e5 as u32).step_by(2).collect();

    let file = File::create(out_path).expect("failed to create Lean certificate file");
    let mut w = BufWriter::new(file);

    writeln!(w, "import Solitary10.Certificate").unwrap();
    writeln!(w, "set_option maxRecDepth 65536").unwrap();
    writeln!(w, "set_option maxHeartbeats 4000000").unwrap();
    writeln!(w).unwrap();
    writeln!(w, "namespace Solitary10").unwrap();
    writeln!(w).unwrap();

    let num_threads = std::thread::available_parallelism()
        .map(|n| n.get())
        .unwrap_or(8);

    let next_idx = AtomicUsize::new(0);
    let results: Vec<Option<(u32, LeanCertTree, usize)>> = (0..e5_list.len()).map(|_| None).collect();
    let results_mutex: Vec<std::sync::Mutex<Option<(u32, LeanCertTree, usize)>>> =
        results.into_iter().map(std::sync::Mutex::new).collect();

    std::thread::scope(|s| {
        let mut handles = Vec::with_capacity(num_threads.min(e5_list.len()));
        for _ in 0..num_threads.min(e5_list.len()) {
            handles.push(s.spawn(|| loop {
                let idx = next_idx.fetch_add(1, Ordering::Relaxed);
                if idx >= e5_list.len() {
                    break;
                }
                let e5 = e5_list[idx];
                let tree = build_root_cert(target_omega, e5, table);
                let root_st = ExportState {
                    target_omega,
                    fixed: vec![(5, e5)],
                    free: Vec::new(),
                    cursor: 7,
                    e5,
                    v3_fixed: 0,
                    v5_fixed: 0,
                    mod8_fixed: ExportState::sigma_mod8_step(5, e5),
                    forbid_v5: Vec::new(),
                    forced_v5: Vec::new(),
                };
                assert!(
                    check_cert_mirror(&root_st, &tree, table),
                    "Internal mirror check failed at omega={}, e5={}",
                    target_omega,
                    e5
                );
                let n = tree.node_count();
                eprintln!(
                    "  [export omega={}] e5={:2}: {} nodes ({:.3}s)",
                    target_omega,
                    e5,
                    n,
                    t0.elapsed().as_secs_f64()
                );
                *results_mutex[idx].lock().unwrap() = Some((e5, tree, n));
            }));
        }
        for h in handles {
            h.join().unwrap();
        }
    });

    let mut total_nodes = 0usize;
    for cell in results_mutex {
        let (e5, tree, n) = cell.into_inner().unwrap().unwrap();
        total_nodes += n;

        let def_name = format!("certOmega{}_e{}", target_omega, e5);
        let thm_name = format!("check_omega{}_e{}", target_omega, e5);
        write!(w, "def {} : CertTree := ", def_name).unwrap();
        write_tree(&mut w, &tree).unwrap();
        writeln!(w).unwrap();
        writeln!(
            w,
            "theorem {} : checkCert (rootState {} {}) {} = true := by decide",
            thm_name, target_omega, e5, def_name
        )
        .unwrap();
        writeln!(w).unwrap();
    }

    writeln!(w, "end Solitary10").unwrap();
    w.flush().unwrap();
    println!(
        "Exported omega={} certificate to {} ({} total nodes across {} e5 cases, {:.3}s)",
        target_omega,
        out_path,
        total_nodes,
        e5_list.len(),
        t0.elapsed().as_secs_f64()
    );
    total_nodes
}

pub fn export_lean_magnitude_certificates(
    exp10: u32,
    min_omega: usize,
    max_omega: usize,
    lean_solitary_dir: &str,
    table: &PrimeTable,
) -> (usize, usize) {
    let t0 = Instant::now();
    assert!(min_omega >= 8 && max_omega >= min_omega);
    let bound = BigUint::from_u64(10).pow_u32(exp10);
    let out_dir = std::path::Path::new(lean_solitary_dir);

    let mut cases: Vec<(usize, u32)> = Vec::new();
    for k in min_omega..=max_omega {
        let max_e5 = 1 + (k - 1) * (k - 2);
        for e5 in (2..=max_e5 as u32).step_by(2) {
            cases.push((k, e5));
        }
    }

    let num_threads = std::thread::available_parallelism()
        .map(|n| n.get())
        .unwrap_or(8);
    let next_idx = AtomicUsize::new(0);
    let slots: Vec<std::sync::Mutex<Option<(usize, u32, LeanCertTree, usize)>>> =
        (0..cases.len()).map(|_| std::sync::Mutex::new(None)).collect();

    std::thread::scope(|s| {
        let workers = num_threads.min(cases.len()).max(1);
        for _ in 0..workers {
            s.spawn(|| loop {
                let idx = next_idx.fetch_add(1, Ordering::Relaxed);
                if idx >= cases.len() {
                    break;
                }
                let (k, e5) = cases[idx];
                let tree = build_root_cert_bound(k, e5, Some(&bound), table);
                let root_st = ExportState {
                    target_omega: k,
                    fixed: vec![(5, e5)],
                    free: Vec::new(),
                    cursor: 7,
                    e5,
                    v3_fixed: 0,
                    v5_fixed: 0,
                    mod8_fixed: ExportState::sigma_mod8_step(5, e5),
                    forbid_v5: Vec::new(),
                    forced_v5: Vec::new(),
                };
                assert!(
                    check_cert_mirror_bound(&root_st, &tree, Some(&bound), table),
                    "Magnitude mirror check failed at exp10={}, omega={}, e5={}",
                    exp10,
                    k,
                    e5
                );
                let n = tree.node_count();
                *slots[idx].lock().unwrap() = Some((k, e5, tree, n));
            });
        }
    });

    let items: Vec<(usize, u32, LeanCertTree, usize)> =
        slots.into_iter().map(|m| m.into_inner().unwrap().unwrap()).collect();
    let total_nodes: usize = items.iter().map(|x| x.3).sum();

    // Base module holding the decimal bound constant
    {
        let base_path = out_dir.join(format!("CertMag{}Base.lean", exp10));
        let mut bw = BufWriter::new(File::create(base_path).expect("failed creating Base.lean"));
        writeln!(bw, "import Solitary10.Certificate").unwrap();
        writeln!(bw).unwrap();
        writeln!(bw, "namespace Solitary10").unwrap();
        writeln!(bw).unwrap();
        writeln!(
            bw,
            "def magBound{} : Nat := 1{}",
            exp10,
            "0".repeat(exp10 as usize)
        )
        .unwrap();
        writeln!(
            bw,
            "theorem magBound{}_eq : magBound{} = 10 ^ {} := by decide",
            exp10, exp10, exp10
        )
        .unwrap();
        writeln!(bw).unwrap();
        writeln!(bw, "end Solitary10").unwrap();
    }

    // Group items into shards of ~1,200 nodes so `lake build` compiles shards in parallel.
    let mut shards: Vec<Vec<(usize, u32, LeanCertTree, usize)>> = Vec::new();
    let mut cur_shard = Vec::new();
    let mut cur_nodes = 0usize;
    for item in items {
        if !cur_shard.is_empty() && cur_nodes + item.3 > 1_200 {
            shards.push(cur_shard);
            cur_shard = Vec::new();
            cur_nodes = 0;
        }
        cur_nodes += item.3;
        cur_shard.push(item);
    }
    if !cur_shard.is_empty() {
        shards.push(cur_shard);
    }

    let shard_count = shards.len();
    for (sidx, shard_items) in shards.into_iter().enumerate() {
        let shard_path = out_dir.join(format!("CertMag{}S{:02}.lean", exp10, sidx));
        let mut sw = BufWriter::new(File::create(shard_path).expect("failed creating shard"));
        writeln!(sw, "import Solitary10.CertMag{}Base", exp10).unwrap();
        writeln!(sw, "set_option maxRecDepth 65536").unwrap();
        writeln!(sw, "set_option maxHeartbeats 8000000").unwrap();
        writeln!(sw).unwrap();
        writeln!(sw, "namespace Solitary10").unwrap();
        writeln!(sw).unwrap();
        for (k, e5, tree, _) in shard_items {
            let def_name = format!("certMag{}_w{}_e{}", exp10, k, e5);
            let thm_name = format!("check_mag{}_w{}_e{}", exp10, k, e5);
            write!(sw, "def {} : CertTree := ", def_name).unwrap();
            write_tree(&mut sw, &tree).unwrap();
            writeln!(sw).unwrap();
            writeln!(
                sw,
                "theorem {} : checkCertBound magBound{} (rootState {} {}) {} = true := by decide",
                thm_name, exp10, k, e5, def_name
            )
            .unwrap();
            writeln!(sw).unwrap();
        }
        writeln!(sw, "end Solitary10").unwrap();
    }

    // Aggregator CertMag{exp10}.lean
    {
        let agg_path = out_dir.join(format!("CertMag{}.lean", exp10));
        let mut aw = BufWriter::new(File::create(agg_path).expect("failed creating CertMag"));
        writeln!(aw, "import Solitary10.CertMag{}Base", exp10).unwrap();
        for sidx in 0..shard_count {
            writeln!(aw, "import Solitary10.CertMag{}S{:02}", exp10, sidx).unwrap();
        }
    }

    // Main unconditional Lean theorem MagBound{exp10}.lean
    let tail_omega = max_omega + 1;
    let tail_primes: Vec<u128> = table
        .primes
        .iter()
        .copied()
        .filter(|&p| p >= 5)
        .take(tail_omega)
        .map(|p| p as u128)
        .collect();
    assert_eq!(tail_primes.len(), tail_omega);
    let mut tail_prod = BigUint::one();
    for &p in &tail_primes {
        tail_prod = tail_prod.mul(&BigUint::from_u128(p));
    }
    let tail_n_min = tail_prod.mul(&tail_prod).mul_u64(121);
    assert!(
        tail_n_min > bound,
        "Analytic tail bound for omega >= {} does not exceed 10^{}",
        tail_omega,
        exp10
    );

    {
        let mb_path = out_dir.join(format!("MagBound{}.lean", exp10));
        let mut mw = BufWriter::new(File::create(mb_path).expect("failed creating MagBound"));
        writeln!(mw, "import Solitary10.Certificate").unwrap();
        writeln!(mw, "import Solitary10.CertMag{}", exp10).unwrap();
        writeln!(mw, "import Solitary10.OmegaEight").unwrap();
        writeln!(mw).unwrap();
        writeln!(mw, "namespace Solitary10").unwrap();
        writeln!(mw).unwrap();

        for k in min_omega..=max_omega {
            let max_e5 = 1 + (k - 1) * (k - 2);
            let e5s: Vec<u32> = (2..=max_e5 as u32).step_by(2).collect();
            writeln!(
                mw,
                "theorem friend_omega_ne_{}_of_le_{} {{N : Nat}} (hN : IsFriendOf10 N)",
                k, exp10
            )
            .unwrap();
            writeln!(
                mw,
                "    (hLe : N ≤ 10 ^ {}) : (factorList N).length ≠ {} := by",
                exp10, k
            )
            .unwrap();
            writeln!(mw, "  intro hk").unwrap();
            writeln!(mw, "  have hLe' : N ≤ magBound{} := by rw [magBound{}_eq]; exact hLe", exp10, exp10).unwrap();
            writeln!(mw, "  have hb := friend_e5_bound_of_omega hN").unwrap();
            writeln!(mw, "  rw [hk] at hb").unwrap();
            let disj: Vec<String> = e5s.iter().map(|e| format!("vp 5 N = {}", e)).collect();
            writeln!(mw, "  have he5 : {} := by omega", disj.join(" ∨ ")).unwrap();
            writeln!(mw, "  have hs := rootStateValid hN hk").unwrap();
            let rcases_pat = vec!["h"; e5s.len()].join(" | ");
            writeln!(mw, "  rcases he5 with {} <;> rw [h] at hs", rcases_pat).unwrap();
            for e5 in &e5s {
                writeln!(
                    mw,
                    "  · exact checkCertBound_sound hN (fun _ => hLe') certMag{}_w{}_e{} (rootState {} {}) hs check_mag{}_w{}_e{}",
                    exp10, k, e5, k, e5, exp10, k, e5
                )
                .unwrap();
            }
            writeln!(mw).unwrap();
        }

        // Tail lower bound theorem for omega >= tail_omega
        writeln!(
            mw,
            "theorem friend_gt_10_pow_{}_of_omega_ge_{} {{N : Nat}} (hN : IsFriendOf10 N)",
            exp10, tail_omega
        )
        .unwrap();
        writeln!(
            mw,
            "    (hlen : (factorList N).length ≥ {}) : N > 10 ^ {} := by",
            tail_omega, exp10
        )
        .unwrap();
        writeln!(mw, "  have hprops := factorList_props N hN.1").unwrap();
        writeln!(mw, "  have hpw := hprops.2.2.2.1").unwrap();
        writeln!(mw, "  rcases friend_has_fourth_power hN with ⟨r, hr, hr11, hr4⟩").unwrap();
        writeln!(
            mw,
            "  have hr_dvd : r ∣ N := Nat.dvd_trans (dvd_self_pow_pos (by decide : 4 ≥ 1)) hr4"
        )
        .unwrap();
        writeln!(mw, "  have hr_mem := hprops.2.2.2.2 r hr hr_dvd").unwrap();
        writeln!(
            mw,
            "  have hall_p : ∀ pe ∈ factorList N, IsPrime pe.1 ∧ pe.1 ≥ 5 ∧ pe.2 ≥ 2 := by"
        )
        .unwrap();
        writeln!(mw, "    intro pe hmem").unwrap();
        writeln!(mw, "    have hs := hprops.2.2.1 pe hmem").unwrap();
        writeln!(
            mw,
            "    have hdvd : pe.1 ∣ N := Nat.dvd_trans (dvd_self_pow_pos hs.2.1) hs.2.2.1"
        )
        .unwrap();
        writeln!(
            mw,
            "    exact ⟨hs.1, friend_least_prime_five hN hs.1 hdvd, (friend_factor_even hN hmem).2⟩"
        )
        .unwrap();
        writeln!(
            mw,
            "  have hP_ge1 : ∀ xs : List (Nat × Nat), (∀ pe ∈ xs, IsPrime pe.1 ∧ pe.1 ≥ 5 ∧ pe.2 ≥ 2) → listProdP xs ≥ 1 := by"
        )
        .unwrap();
        writeln!(mw, "    intro xs hxs; induction xs with").unwrap();
        writeln!(mw, "    | nil => decide").unwrap();
        writeln!(
            mw,
            "    | cons y ys ihy => rw [listProdP_cons]; have hy := (hxs y (by simp)).2.1; exact Nat.mul_pos (by omega) (ihy fun z hz => hxs z (by simp [hz]))"
        )
        .unwrap();
        writeln!(
            mw,
            "  have hEx_ge1 : ∀ xs : List (Nat × Nat), (∀ pe ∈ xs, IsPrime pe.1 ∧ pe.1 ≥ 5 ∧ pe.2 ≥ 2) → listProdExcess xs ≥ 1 := by"
        )
        .unwrap();
        writeln!(mw, "    intro xs hxs; induction xs with").unwrap();
        writeln!(mw, "    | nil => decide").unwrap();
        writeln!(
            mw,
            "    | cons y ys ihy => rw [listProdExcess_cons]; have hy := (hxs y (by simp)).2.1; exact Nat.mul_pos (Nat.pow_pos (by omega)) (ihy fun z hz => hxs z (by simp [hz]))"
        )
        .unwrap();
        writeln!(
            mw,
            "  have hEx_mem : ∀ xs : List (Nat × Nat), (∀ pe ∈ xs, IsPrime pe.1 ∧ pe.1 ≥ 5 ∧ pe.2 ≥ 2) → ∀ pe ∈ xs, pe.1 ^ (pe.2 - 2) ≤ listProdExcess xs := by"
        )
        .unwrap();
        writeln!(mw, "    intro xs hxs pe hmem; induction xs with").unwrap();
        writeln!(mw, "    | nil => cases hmem").unwrap();
        writeln!(mw, "    | cons y ys ihy =>").unwrap();
        writeln!(mw, "      rw [listProdExcess_cons]; rcases List.mem_cons.mp hmem with rfl | hys").unwrap();
        writeln!(
            mw,
            "      · have h1 := hEx_ge1 ys (fun z hz => hxs z (by simp [hz])); calc pe.1 ^ (pe.2 - 2) = pe.1 ^ (pe.2 - 2) * 1 := (Nat.mul_one _).symm; _ ≤ pe.1 ^ (pe.2 - 2) * listProdExcess ys := Nat.mul_le_mul_left _ h1"
        )
        .unwrap();
        writeln!(
            mw,
            "      · have hy := (hxs y (by simp)).2.1; have hy_pos : y.1 ^ (y.2 - 2) ≥ 1 := Nat.pow_pos (by omega); calc pe.1 ^ (pe.2 - 2) ≤ listProdExcess ys := ihy (fun z hz => hxs z (by simp [hz])) hys; _ = 1 * listProdExcess ys := (Nat.one_mul _).symm; _ ≤ y.1 ^ (y.2 - 2) * listProdExcess ys := Nat.mul_le_mul_right _ hy_pos"
        )
        .unwrap();
        writeln!(mw, "  have hr_vp4 : vp r N ≥ 4 := by").unwrap();
        writeln!(mw, "    have hvp := vp_pow_dvd r N hr.1 hN.1").unwrap();
        writeln!(mw, "    by_cases hlt : vp r N < 4").unwrap();
        writeln!(
            mw,
            "    · exfalso; have hr_pow : r ^ (vp r N + 1) ∣ r ^ 4 := Nat.pow_dvd_pow r (by omega); have hr_n : r ^ (vp r N + 1) ∣ N := Nat.dvd_trans hr_pow hr4; rcases hr_n with ⟨t, ht⟩; have hpos : r ^ vp r N > 0 := Nat.pow_pos (by omega); have hdiv : N / r ^ vp r N = r * t := by conv => lhs; arg 1; rw [ht]; rw [Nat.pow_succ, Nat.mul_assoc]; exact Nat.mul_div_cancel_left (r * t) hpos; exact hvp.2 ⟨t, hdiv⟩"
        )
        .unwrap();
        writeln!(mw, "    · omega").unwrap();
        writeln!(mw, "  have hEx_bound : listProdExcess (factorList N) ≥ 121 := by").unwrap();
        writeln!(mw, "    have hm := hEx_mem (factorList N) hall_p (r, vp r N) hr_mem; dsimp at hm").unwrap();
        writeln!(mw, "    have hex_ge : 121 ≤ r ^ (vp r N - 2) := by have h121 : (121 : Nat) = 11 ^ 2 := by decide; rw [h121]; calc 11 ^ 2 ≤ r ^ 2 := Nat.pow_le_pow_left hr11 2; _ ≤ r ^ (vp r N - 2) := Nat.pow_le_pow_right (by omega) (by omega)").unwrap();
        writeln!(mw, "    omega").unwrap();

        let tail_prod_str = tail_prod.to_string();
        writeln!(mw, "  have hP_bound : listProdP (factorList N) ≥ {} := by", tail_prod_str).unwrap();
        writeln!(mw, "    cases hfl : factorList N with").unwrap();
        writeln!(mw, "    | nil => rw [hfl] at hlen; simp at hlen").unwrap();
        for idx in 1..=tail_omega {
            let indent = "  ".repeat(idx + 1);
            let prev_l = if idx == 1 { String::new() } else { format!("l{}", idx - 1) };
            let cur_x = format!("x{}", idx);
            let cur_l = format!("l{}", idx);
            if idx == 1 {
                writeln!(mw, "{}| cons {} {} =>", indent, cur_x, cur_l).unwrap();
            } else {
                writeln!(mw, "{}cases {} with", indent, prev_l).unwrap();
                writeln!(mw, "{}| nil => rw [hfl] at hlen; simp at hlen", indent).unwrap();
                writeln!(mw, "{}| cons {} {} =>", indent, cur_x, cur_l).unwrap();
            }
        }
        let body_ind = "  ".repeat(tail_omega + 2);
        writeln!(mw, "{}rw [hfl] at hpw hall_p", body_ind).unwrap();
        for idx in 1..tail_omega {
            let pw_prev = if idx == 1 { "hpw".to_string() } else { format!("hpw{}.2", idx - 1) };
            writeln!(mw, "{}have hpw{} := List.pairwise_cons.mp {}", body_ind, idx, pw_prev).unwrap();
        }
        for idx in 1..=tail_omega {
            writeln!(mw, "{}have hx{} := hall_p x{} (by simp)", body_ind, idx, idx).unwrap();
        }
        writeln!(mw, "{}have hx1_ge : x1.1 ≥ 5 := hx1.2.1", body_ind).unwrap();
        for idx in 2..=tail_omega {
            let p_prev = tail_primes[idx - 2];
            let p_cur = tail_primes[idx - 1];
            writeln!(
                mw,
                "{}have hx{}_ge : x{}.1 ≥ {} := by",
                body_ind, idx, idx, p_cur
            )
            .unwrap();
            writeln!(
                mw,
                "{}  have hlt := hpw{}.1 x{} (by simp)",
                body_ind, idx - 1, idx
            )
            .unwrap();
            for c in (p_prev + 1)..p_cur {
                let d = smallest_divisor_odd(if c % 2 == 0 { c } else { c }, table);
                let d = if c % 2 == 0 { 2 } else { d };
                writeln!(
                    mw,
                    "{}  have hc{}_{} : x{}.1 ≠ {} := fun h => by have hp := hx{}.1; rw [h] at hp; rcases hp.2 {} ⟨{}, rfl⟩ with h1 | h2 <;> omega",
                    body_ind, idx, c, idx, c, idx, d, c / d
                )
                .unwrap();
            }
            writeln!(mw, "{}  omega", body_ind).unwrap();
        }
        writeln!(
            mw,
            "{}have htl_ge1 := hP_ge1 l{} (fun z hz => hall_p z (by simp [hz]))",
            body_ind, tail_omega
        )
        .unwrap();
        let rw_chain = vec!["listProdP_cons"; tail_omega].join(", ");
        writeln!(mw, "{}rw [{}]", body_ind, rw_chain).unwrap();
        // Product monotonicity chain
        writeln!(mw, "{}have hx{}_tail : x{}.1 * listProdP l{} ≥ {} := by", body_ind, tail_omega, tail_omega, tail_omega, tail_primes[tail_omega - 1]).unwrap();
        writeln!(mw, "{}  calc {} ≤ x{}.1 := hx{}_ge", body_ind, tail_primes[tail_omega - 1], tail_omega, tail_omega).unwrap();
        writeln!(mw, "{}    _ = x{}.1 * 1 := (Nat.mul_one _).symm", body_ind, tail_omega).unwrap();
        writeln!(mw, "{}    _ ≤ x{}.1 * listProdP l{} := Nat.mul_le_mul_left _ htl_ge1", body_ind, tail_omega, tail_omega).unwrap();
        // Nest Nat.mul_le_mul from right to left
        let mut expr = format!("hx{}_tail", tail_omega);
        for idx in (2..tail_omega).rev() {
            expr = format!("Nat.mul_le_mul hx{}_ge ({})", idx, expr);
        }
        expr = format!("Nat.mul_le_mul hx1_ge ({})", expr);
        writeln!(mw, "{}have hmul_all := {}", body_ind, expr).unwrap();
        let mut num_expr = format!("{}", tail_primes[tail_omega - 1]);
        for idx in (0..tail_omega - 1).rev() {
            num_expr = format!("{} * ({})", tail_primes[idx], num_expr);
        }
        writeln!(
            mw,
            "{}have heval_p : {} = {} := by decide",
            body_ind, num_expr, tail_prod_str
        )
        .unwrap();
        writeln!(mw, "{}omega", body_ind).unwrap();
        writeln!(
            mw,
            "  have hN_eq : N = (listProdP (factorList N) * listProdP (factorList N)) * listProdExcess (factorList N) := by"
        )
        .unwrap();
        writeln!(mw, "    conv => lhs; rw [← hprops.1]").unwrap();
        writeln!(
            mw,
            "    exact listProdPow_eq_sq_mul_excess (factorList N) (fun pe h => (hall_p pe h).2.2)"
        )
        .unwrap();
        writeln!(
            mw,
            "  have hsq := Nat.mul_le_mul hP_bound hP_bound"
        )
        .unwrap();
        writeln!(
            mw,
            "  have hfinal := Nat.mul_le_mul hsq hEx_bound"
        )
        .unwrap();
        writeln!(
            mw,
            "  have heval_n : 10 ^ {} < ({} * {}) * 121 := by decide",
            exp10, tail_prod_str, tail_prod_str
        )
        .unwrap();
        writeln!(mw, "  omega").unwrap();
        writeln!(mw).unwrap();

        // Final unconditional theorem combining friend_omega_ge_8, refutations for k=min_omega..=max_omega, and tail
        writeln!(
            mw,
            "/-- Main kernel-checked magnitude lower bound: any friend of 10 satisfies `N > 10^{}`. -/",
            exp10
        )
        .unwrap();
        writeln!(
            mw,
            "theorem friend_gt_10_pow_{} {{N : Nat}} (hN : IsFriendOf10 N) : N > 10 ^ {} := by",
            exp10, exp10
        )
        .unwrap();
        writeln!(mw, "  by_cases hgt : N > 10 ^ {}", exp10).unwrap();
        writeln!(mw, "  · exact hgt").unwrap();
        writeln!(mw, "  · exfalso").unwrap();
        writeln!(mw, "    have hle : N ≤ 10 ^ {} := by omega", exp10).unwrap();
        writeln!(mw, "    have h8 := friend_omega_ge_8 hN").unwrap();
        for k in min_omega..=max_omega {
            writeln!(
                mw,
                "    have hne{} := friend_omega_ne_{}_of_le_{} hN hle",
                k, k, exp10
            )
            .unwrap();
        }
        writeln!(
            mw,
            "    have htail := friend_gt_10_pow_{}_of_omega_ge_{} hN (by omega)",
            exp10, tail_omega
        )
        .unwrap();
        writeln!(mw, "    omega").unwrap();
        writeln!(mw).unwrap();
        writeln!(mw, "end Solitary10").unwrap();
    }

    println!(
        "Exported Lean magnitude 10^{} (omega={}..={}) to {}: {} total nodes across {} shards ({} e5 trees, {:.3}s)",
        exp10,
        min_omega,
        max_omega,
        lean_solitary_dir,
        total_nodes,
        shard_count,
        cases.len(),
        t0.elapsed().as_secs_f64()
    );
    (total_nodes, shard_count)
}

#[cfg(test)]
mod tests {
    use super::*;

    fn root_export_state(target_omega: usize, e5: u32) -> ExportState {
        ExportState {
            target_omega,
            fixed: vec![(5, e5)],
            free: Vec::new(),
            cursor: 7,
            e5,
            v3_fixed: 0,
            v5_fixed: 0,
            mod8_fixed: ExportState::sigma_mod8_step(5, e5),
            forbid_v5: Vec::new(),
            forced_v5: Vec::new(),
        }
    }

    #[test]
    fn test_export_omega6_mirror() {
        let table = PrimeTable::new(50_000);
        for e5 in (2u32..=20).step_by(2) {
            let tree = build_root_cert(6, e5, &table);
            assert!(check_cert_mirror(&root_export_state(6, e5), &tree, &table));
        }
    }

    #[test]
    fn test_export_omega7_mirror() {
        let table = PrimeTable::new(500_000);
        let e5s: Vec<u32> = (2u32..=30).step_by(2).collect();
        let next = AtomicUsize::new(0);
        std::thread::scope(|s| {
            let nthreads = std::thread::available_parallelism()
                .map(|n| n.get())
                .unwrap_or(8)
                .min(e5s.len());
            for _ in 0..nthreads {
                s.spawn(|| loop {
                    let i = next.fetch_add(1, Ordering::Relaxed);
                    if i >= e5s.len() {
                        break;
                    }
                    let e5 = e5s[i];
                    let tree = build_root_cert(7, e5, &table);
                    assert!(check_cert_mirror(&root_export_state(7, e5), &tree, &table));
                });
            }
        });
    }

    #[test]
    fn test_export_mag26_mirror() {
        let table = PrimeTable::new(100_000);
        let bound = BigUint::from_u64(10).pow_u32(26);
        for k in 8..=9 {
            let max_e5 = 1 + (k - 1) * (k - 2);
            for e5 in (2..=max_e5 as u32).step_by(2) {
                let tree = build_root_cert_bound(k, e5, Some(&bound), &table);
                assert!(check_cert_mirror_bound(
                    &root_export_state(k, e5),
                    &tree,
                    Some(&bound),
                    &table
                ));
            }
        }
    }
}
