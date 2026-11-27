use std::cmp::Ordering;
use std::fmt;

/// Arbitrary-precision unsigned integer in base 2^32 (little-endian limbs).
/// Used for 100% exact rational comparisons and divisor arithmetic without floats.
#[derive(Clone, Eq, PartialEq, Hash, Debug)]
pub struct BigUint {
    limbs: Vec<u32>,
}

impl BigUint {
    pub fn zero() -> Self {
        Self { limbs: Vec::new() }
    }

    pub fn one() -> Self {
        Self { limbs: vec![1] }
    }

    pub fn from_u64(v: u64) -> Self {
        if v == 0 {
            return Self::zero();
        }
        let lo = v as u32;
        let hi = (v >> 32) as u32;
        if hi == 0 {
            Self { limbs: vec![lo] }
        } else {
            Self { limbs: vec![lo, hi] }
        }
    }

    pub fn from_u128(v: u128) -> Self {
        if v == 0 {
            return Self::zero();
        }
        let mut limbs = Vec::with_capacity(4);
        let mut x = v;
        while x > 0 {
            limbs.push(x as u32);
            x >>= 32;
        }
        Self { limbs }
    }

    fn trim(&mut self) {
        while self.limbs.last() == Some(&0) {
            self.limbs.pop();
        }
    }

    pub fn is_zero(&self) -> bool {
        self.limbs.is_empty()
    }

    pub fn is_one(&self) -> bool {
        self.limbs.len() == 1 && self.limbs[0] == 1
    }

    pub fn bit_len(&self) -> usize {
        if self.limbs.is_empty() {
            return 0;
        }
        let top = *self.limbs.last().unwrap();
        (self.limbs.len() - 1) * 32 + (32 - top.leading_zeros() as usize)
    }

    pub fn get_bit(&self, idx: usize) -> bool {
        let limb_idx = idx / 32;
        if limb_idx >= self.limbs.len() {
            return false;
        }
        ((self.limbs[limb_idx] >> (idx % 32)) & 1) == 1
    }

    fn set_bit(&mut self, idx: usize) {
        let limb_idx = idx / 32;
        if limb_idx >= self.limbs.len() {
            self.limbs.resize(limb_idx + 1, 0);
        }
        self.limbs[limb_idx] |= 1u32 << (idx % 32);
    }

    fn shl1_add_bit(&mut self, bit: bool) {
        let mut carry = u32::from(bit);
        for limb in &mut self.limbs {
            let next_carry = *limb >> 31;
            *limb = (*limb << 1) | carry;
            carry = next_carry;
        }
        if carry != 0 {
            self.limbs.push(carry);
        }
    }

    pub fn to_u128(&self) -> Option<u128> {
        if self.limbs.len() > 4 {
            return None;
        }
        let mut res = 0u128;
        for (i, &limb) in self.limbs.iter().enumerate() {
            res |= (limb as u128) << (32 * i);
        }
        Some(res)
    }

    pub fn add(&self, rhs: &Self) -> Self {
        let n = self.limbs.len().max(rhs.limbs.len());
        let mut out = Vec::with_capacity(n + 1);
        let mut carry = 0u64;
        for i in 0..n {
            let a = *self.limbs.get(i).unwrap_or(&0) as u64;
            let b = *rhs.limbs.get(i).unwrap_or(&0) as u64;
            let s = a + b + carry;
            out.push(s as u32);
            carry = s >> 32;
        }
        if carry > 0 {
            out.push(carry as u32);
        }
        let mut res = Self { limbs: out };
        res.trim();
        res
    }

    pub fn sub(&self, rhs: &Self) -> Self {
        assert!(self >= rhs, "BigUint underflow in sub");
        let mut out = Vec::with_capacity(self.limbs.len());
        let mut borrow = 0i64;
        for i in 0..self.limbs.len() {
            let a = self.limbs[i] as i64;
            let b = *rhs.limbs.get(i).unwrap_or(&0) as i64;
            let mut diff = a - b - borrow;
            if diff < 0 {
                diff += 1i64 << 32;
                borrow = 1;
            } else {
                borrow = 0;
            }
            out.push(diff as u32);
        }
        let mut res = Self { limbs: out };
        res.trim();
        res
    }

    pub fn mul(&self, rhs: &Self) -> Self {
        if self.is_zero() || rhs.is_zero() {
            return Self::zero();
        }
        let mut out = vec![0u32; self.limbs.len() + rhs.limbs.len()];
        for (i, &a) in self.limbs.iter().enumerate() {
            let mut carry = 0u64;
            let a64 = a as u64;
            for (j, &b) in rhs.limbs.iter().enumerate() {
                let cur = out[i + j] as u64 + a64 * (b as u64) + carry;
                out[i + j] = cur as u32;
                carry = cur >> 32;
            }
            out[i + rhs.limbs.len()] = (out[i + rhs.limbs.len()] as u64 + carry) as u32;
        }
        let mut res = Self { limbs: out };
        res.trim();
        res
    }

    pub fn mul_u64(&self, rhs: u64) -> Self {
        if rhs == 0 || self.is_zero() {
            return Self::zero();
        }
        if rhs <= u32::MAX as u64 {
            let mut out = Vec::with_capacity(self.limbs.len() + 1);
            let mut carry = 0u64;
            for &a in &self.limbs {
                let cur = (a as u64) * rhs + carry;
                out.push(cur as u32);
                carry = cur >> 32;
            }
            if carry > 0 {
                out.push(carry as u32);
            }
            let mut res = Self { limbs: out };
            res.trim();
            return res;
        }
        self.mul(&Self::from_u64(rhs))
    }

    pub fn div_rem_u64(&self, d: u64) -> (Self, u64) {
        assert!(d > 0, "division by zero");
        if self.is_zero() {
            return (Self::zero(), 0);
        }
        if d <= u32::MAX as u64 {
            let mut q = vec![0u32; self.limbs.len()];
            let mut rem = 0u64;
            for i in (0..self.limbs.len()).rev() {
                let cur = (rem << 32) | (self.limbs[i] as u64);
                q[i] = (cur / d) as u32;
                rem = cur % d;
            }
            let mut q_big = Self { limbs: q };
            q_big.trim();
            return (q_big, rem);
        }
        let (q, r) = self.div_rem(&Self::from_u64(d));
        let rem = r.to_u128().unwrap() as u64;
        (q, rem)
    }

    pub fn div_rem(&self, rhs: &Self) -> (Self, Self) {
        assert!(!rhs.is_zero(), "division by zero");
        if self < rhs {
            return (Self::zero(), self.clone());
        }
        if rhs.limbs.len() == 1 {
            let (q, r) = self.div_rem_u64(rhs.limbs[0] as u64);
            return (q, Self::from_u64(r));
        }
        let mut q = Self::zero();
        let mut r = Self::zero();
        for i in (0..self.bit_len()).rev() {
            r.shl1_add_bit(self.get_bit(i));
            if &r >= rhs {
                r = r.sub(rhs);
                q.set_bit(i);
            }
        }
        q.trim();
        r.trim();
        (q, r)
    }

    pub fn gcd(a: &Self, b: &Self) -> Self {
        let mut x = a.clone();
        let mut y = b.clone();
        while !y.is_zero() {
            let (_, r) = x.div_rem(&y);
            x = y;
            y = r;
        }
        x
    }

    pub fn pow_u32(&self, mut exp: u32) -> Self {
        let mut base = self.clone();
        let mut acc = Self::one();
        while exp > 0 {
            if exp & 1 == 1 {
                acc = acc.mul(&base);
            }
            exp >>= 1;
            if exp > 0 {
                base = base.mul(&base);
            }
        }
        acc
    }

    pub fn pow_u64_u32(base: u64, exp: u32) -> Self {
        Self::from_u64(base).pow_u32(exp)
    }

    #[inline]
    pub fn low_u64(&self) -> u64 {
        let lo = self.limbs.first().copied().unwrap_or(0) as u64;
        let hi = self.limbs.get(1).copied().unwrap_or(0) as u64;
        lo | (hi << 32)
    }

    pub fn to_approx_f64(&self) -> f64 {
        let n = self.limbs.len();
        if n == 0 {
            return 0.0;
        }
        let take = n.min(3);
        let exp_bits = (n - take) * 32;
        if exp_bits >= 1024 {
            return f64::INFINITY;
        }
        let mut val = 0.0f64;
        let mut mult = 1.0f64;
        let base = 4_294_967_296.0f64;
        for i in (n - take)..n {
            val += (self.limbs[i] as f64) * mult;
            mult *= base;
        }
        val * 2.0f64.powi(exp_bits as i32)
    }
}

impl Ord for BigUint {
    fn cmp(&self, other: &Self) -> Ordering {
        match self.limbs.len().cmp(&other.limbs.len()) {
            Ordering::Equal => {
                for i in (0..self.limbs.len()).rev() {
                    match self.limbs[i].cmp(&other.limbs[i]) {
                        Ordering::Equal => continue,
                        non_eq => return non_eq,
                    }
                }
                Ordering::Equal
            }
            non_eq => non_eq,
        }
    }
}

impl PartialOrd for BigUint {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

impl fmt::Display for BigUint {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        if self.is_zero() {
            return f.write_str("0");
        }
        let mut tmp = self.clone();
        let mut chunks = Vec::new();
        while !tmp.is_zero() {
            let (q, r) = tmp.div_rem_u64(1_000_000_000);
            chunks.push(r as u32);
            tmp = q;
        }
        let top = chunks.pop().unwrap();
        write!(f, "{}", top)?;
        for &c in chunks.iter().rev() {
            write!(f, "{:09}", c)?;
        }
        Ok(())
    }
}

/// Exact positive rational number num / den.
#[derive(Clone, Eq, PartialEq, Debug)]
pub struct BigRat {
    pub num: BigUint,
    pub den: BigUint,
}

impl BigRat {
    pub fn one() -> Self {
        Self {
            num: BigUint::one(),
            den: BigUint::one(),
        }
    }

    pub fn from_u64s(n: u64, d: u64) -> Self {
        assert!(d > 0);
        let g = gcd_u64(n, d);
        Self {
            num: BigUint::from_u64(n / g),
            den: BigUint::from_u64(d / g),
        }
    }

    pub fn from_big(num: BigUint, den: BigUint) -> Self {
        assert!(!den.is_zero());
        let g = BigUint::gcd(&num, &den);
        if g.is_one() {
            Self { num, den }
        } else {
            let (n, _) = num.div_rem(&g);
            let (d, _) = den.div_rem(&g);
            Self { num: n, den: d }
        }
    }

    pub fn mul_raw(&self, num: &BigUint, den: &BigUint) -> Self {
        Self {
            num: self.num.mul(num),
            den: self.den.mul(den),
        }
    }

    pub fn mul_u64s_raw(&self, num: u64, den: u64) -> Self {
        Self {
            num: self.num.mul_u64(num),
            den: self.den.mul_u64(den),
        }
    }

    pub fn mul_u128s_raw(&self, num: u128, den: u128) -> Self {
        if num <= u64::MAX as u128 && den <= u64::MAX as u128 {
            return self.mul_u64s_raw(num as u64, den as u64);
        }
        Self {
            num: self.num.mul(&BigUint::from_u128(num)),
            den: self.den.mul(&BigUint::from_u128(den)),
        }
    }

    pub fn reduce(&self) -> Self {
        Self::from_big(self.num.clone(), self.den.clone())
    }

    pub fn cmp_nine_fifths(&self) -> Ordering {
        let lhs = self.num.mul_u64(5);
        let rhs = self.den.mul_u64(9);
        lhs.cmp(&rhs)
    }

    pub fn cmp_rat(&self, other: &Self) -> Ordering {
        let lhs = self.num.mul(&other.den);
        let rhs = other.num.mul(&self.den);
        lhs.cmp(&rhs)
    }

    pub fn abs_diff_from_nine_fifths(&self) -> Self {
        let lhs = self.num.mul_u64(5);
        let rhs = self.den.mul_u64(9);
        let diff = if lhs >= rhs {
            lhs.sub(&rhs)
        } else {
            rhs.sub(&lhs)
        };
        Self::from_big(diff, self.den.mul_u64(5))
    }

    pub fn to_approx_f64(&self) -> f64 {
        if self.num.is_zero() {
            return 0.0;
        }
        let nb = self.num.bit_len();
        let db = self.den.bit_len();
        let shift_n = nb.saturating_sub(53);
        let shift_d = db.saturating_sub(53);
        let n_hi = approx_top_f64(&self.num, shift_n);
        let d_hi = approx_top_f64(&self.den, shift_d);
        let exp_diff = (shift_n as i32) - (shift_d as i32);
        (n_hi / d_hi) * (exp_diff as f64).exp2()
    }
}

fn approx_top_f64(x: &BigUint, shift: usize) -> f64 {
    if x.is_zero() {
        return 0.0;
    }
    let mut val = 0.0f64;
    let top = x.bit_len();
    let start = shift;
    for b in (start..top).rev() {
        val = val * 2.0 + if x.get_bit(b) { 1.0 } else { 0.0 };
    }
    val
}

pub fn gcd_u64(mut a: u64, mut b: u64) -> u64 {
    while b != 0 {
        let t = a % b;
        a = b;
        b = t;
    }
    a
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_biguint_ops() {
        let a = BigUint::from_u64(1_000_000_007);
        let b = BigUint::from_u64(998_244_353);
        let prod = a.mul(&b);
        assert_eq!(prod.to_u128(), Some(1_000_000_007u128 * 998_244_353u128));
        let (q, r) = prod.div_rem(&a);
        assert_eq!(q, b);
        assert!(r.is_zero());
        let p = BigUint::pow_u64_u32(5, 25);
        assert_eq!(p.to_string(), "298023223876953125");
    }
}
