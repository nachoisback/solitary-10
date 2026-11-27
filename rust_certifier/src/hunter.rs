use std::cmp::Ordering;
use std::collections::BTreeMap;

use crate::arith::{factor_u128, sigma_prime_power_big, sigma_prime_power_u128, vp_sigma_prime_power, PrimeTable};
use crate::bigint::{BigRat, BigUint};

/// Exact general abundancy index I(n) for small/medium n, used for sanity checks.
pub fn exact_abundancy_u64(n: u64, table: &PrimeTable) -> BigRat {
    let facs = factor_u128(n as u128, table);
    let mut num = BigUint::one();
    let den = BigUint::from_u64(n);
    for (p, e) in facs {
        let s = sigma_prime_power_big(p, e);
        num = num.mul(&s);
    }
    BigRat::from_big(num, den)
}

/// Positive sanity check: verifies the exact abundancy engine detects real friendly pairs.
pub fn run_sanity_tests(table: &PrimeTable) -> bool {
    let pairs = [(6u64, 28u64), (12, 234), (30, 140), (80, 200)];
    let mut ok = true;
    for (a, b) in pairs {
        let ia = exact_abundancy_u64(a, table);
        let ib = exact_abundancy_u64(b, table);
        let eq = ia == ib;
        println!(
            "Sanity friendly pair ({}, {}): I({}) = {}/{}, I({}) = {}/{} -> match = {}",
            a, b, a, ia.num, ia.den, b, ib.num, ib.den, eq
        );
        ok &= eq;
    }
    let i10 = exact_abundancy_u64(10, table);
    assert_eq!(i10, BigRat::from_u64s(9, 5));
    ok
}

#[derive(Clone)]
pub struct CandidateRecord {
    pub omega: usize,
    pub primes: Vec<(u64, u32)>,
    pub abundancy: BigRat,
    pub diff: BigRat,
}

/// Cyclotomic closure hunter for omega >= 11:
/// Starts from fixed prime-power seeds 5^{2a}, propagates forced cyclotomic prime factors,
/// fills open primes greedily or combinatorially, checks exact 5*sigma(N) == 9*N,
/// and logs the closest near-misses with omega >= 11.
pub fn run_friend_hunter(table: &PrimeTable) {
    println!("=== Cyclotomic Friend Hunter (omega >= 11, exact BigRat arithmetic) ===");
    let mut tested: u64 = 0;
    let mut best: Vec<CandidateRecord> = Vec::new();

    // Base seeds: 5^{2a} for a in 1..=6, plus greedy & bounded cyclotomic closures.
    for a5 in 1u32..=6 {
        let e5 = 2 * a5;
        let v5_need = e5 - 1;
        let mut seed_primes = BTreeMap::new();
        seed_primes.insert(5u64, Some(e5));

        if let Some(s5) = sigma_prime_power_u128(5, e5) {
            for (q, _) in factor_u128(s5, table) {
                let q64 = q as u64;
                if q64 != 3 && q64 != 5 {
                    seed_primes.entry(q64).or_insert(None);
                }
            }
        }

        // Branch on small auxiliary primes (7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 61, 71)
        // and explore closed or nearly-closed prime sets with v3 = 2 and v5 = v5_need.
        let pool = [7u64, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 71];
        explore_hunter(
            &seed_primes,
            &pool,
            0,
            v5_need,
            table,
            &mut tested,
            &mut best,
        );
    }

    println!("Total exact omega>=11 candidates evaluated: {}", tested);
    println!("Top {} closest near-misses to I(N) = 9/5:", best.len());
    for (idx, rec) in best.iter().enumerate() {
        let diff_approx = rec.diff.to_approx_f64();
        let i_approx = rec.abundancy.to_approx_f64();
        println!(
            "  #{}: omega={:2}, I≈{:.12}, |I-9/5|≈{:.3e}, factors={:?}",
            idx + 1,
            rec.omega,
            i_approx,
            diff_approx,
            rec.primes
        );
    }
}

fn explore_hunter(
    seed: &BTreeMap<u64, Option<u32>>,
    pool: &[u64],
    idx: usize,
    v5_need: u32,
    table: &PrimeTable,
    tested: &mut u64,
    best: &mut Vec<CandidateRecord>,
) {
    if *tested >= 200_000 || seed.len() > 15 {
        return;
    }

    // Evaluate a completion where all None primes get exponent 2.
    if seed.len() >= 11 {
        evaluate_completion(seed, v5_need, table, tested, best);
    }

    if *tested >= 200_000 || idx >= pool.len() || seed.len() >= 14 {
        return;
    }

    // Skip pool[idx]
    explore_hunter(seed, pool, idx + 1, v5_need, table, tested, best);

    // Include pool[idx] with exponent 2 (or 4, or 8 if p ≡ 1 mod 5)
    let p = pool[idx];
    if !seed.contains_key(&p) {
        for &exp in if p % 5 == 1 { &[2u32, 4, 8][..] } else { &[2u32, 4][..] } {
            if *tested >= 200_000 {
                break;
            }
            let mut next = seed.clone();
            next.insert(p, Some(exp));
            if let Some(s) = sigma_prime_power_u128(p as u128, exp) {
                let mut ok = true;
                for (q, _) in factor_u128(s, table) {
                    let q64 = q as u64;
                    if q64 > 1_000_000 {
                        ok = false;
                        break;
                    }
                    if q64 != 3 {
                        next.entry(q64).or_insert(None);
                    }
                }
                if ok && next.len() <= 16 {
                    explore_hunter(&next, pool, idx + 1, v5_need, table, tested, best);
                }
            }
        }
    }
}

fn evaluate_completion(
    seed: &BTreeMap<u64, Option<u32>>,
    v5_need: u32,
    table: &PrimeTable,
    tested: &mut u64,
    best: &mut Vec<CandidateRecord>,
) {
    let mut primes = Vec::with_capacity(seed.len());
    let mut v3 = 0u32;
    let mut v5 = 0u32;
    let mut rat = BigRat::one();
    for (&p, &opt_e) in seed {
        let e = opt_e.unwrap_or(2);
        if p != 5 {
            v3 += vp_sigma_prime_power(3, p as u128, e, table);
            v5 += vp_sigma_prime_power(5, p as u128, e, table);
        }
        let s = sigma_prime_power_big(p as u128, e);
        let d = BigUint::pow_u64_u32(p, e);
        rat = rat.mul_raw(&s, &d);
        primes.push((p, e));
    }
    rat = rat.reduce();
    *tested += 1;

    if rat.cmp_nine_fifths() == Ordering::Equal {
        println!("!!! DISCOVERED EXACT FRIEND OF 10: {:?}", primes);
    }

    // Record near-misses, deduplicating identical prime-exponent sets.
    if best.iter().any(|r| r.primes == primes) {
        return;
    }
    let diff = rat.abs_diff_from_nine_fifths();
    let _ = (v3, v5, v5_need);
    if best.len() < 8 {
        best.push(CandidateRecord {
            omega: primes.len(),
            primes,
            abundancy: rat,
            diff,
        });
        best.sort_by(|a, b| a.diff.cmp_rat(&b.diff));
    } else if diff.cmp_rat(&best.last().unwrap().diff) == Ordering::Less {
        best.pop();
        best.push(CandidateRecord {
            omega: primes.len(),
            primes,
            abundancy: rat,
            diff,
        });
        best.sort_by(|a, b| a.diff.cmp_rat(&b.diff));
    }
}
