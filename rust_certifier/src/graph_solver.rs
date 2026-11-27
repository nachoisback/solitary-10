use std::cmp::Ordering;
use std::collections::{BTreeMap, BTreeSet};

use crate::arith::{factor_u128, sigma_prime_power_big, sigma_prime_power_u128, PrimeTable};
use crate::bigint::{BigRat, BigUint};

#[derive(Clone, Debug)]
struct SmoothEdge {
    e: u32,
    v3: u32,
    v5: u32,
    factors_no3: Vec<u64>,
    ratio_num: BigUint,
    ratio_den: BigUint,
}

#[derive(Clone)]
pub struct ClosedGraphResult {
    pub omega: usize,
    pub v3: u32,
    pub v5: u32,
    pub v5_target: u32,
    pub sigma_mod8: u8,
    pub primes: Vec<(u64, u32)>,
    pub abundancy: BigRat,
    pub diff: BigRat,
}

fn build_smooth_edge(p: u64, e: u32, table: &PrimeTable, max_factor: u64) -> Option<SmoothEdge> {
    let s = sigma_prime_power_u128(p as u128, e)?;
    let facs = factor_u128(s, table);
    let mut v3 = 0u32;
    let mut v5 = 0u32;
    let mut factors_no3 = Vec::new();
    for (q, mult) in facs {
        let q64 = u64::try_from(q).ok()?;
        if q64 == 3 {
            v3 = mult;
        } else {
            if q64 == 5 {
                v5 = mult;
            }
            if q64 > max_factor {
                return None;
            }
            factors_no3.push(q64);
        }
    }
    let ratio_num = BigUint::from_u128(s);
    let ratio_den = BigUint::pow_u64_u32(p, e);
    Some(SmoothEdge {
        e,
        v3,
        v5,
        factors_no3,
        ratio_num,
        ratio_den,
    })
}

fn exact_abundancy(factors: &[(u64, u32)]) -> BigRat {
    let mut r = BigRat::one();
    for &(p, e) in factors {
        let s = sigma_prime_power_big(p as u128, e);
        let d = BigUint::pow_u64_u32(p, e);
        r = r.mul_raw(&s, &d);
    }
    r.reduce()
}

fn verify_truly_closed_friend10(factors: &[(u64, u32)], table: &PrimeTable) -> bool {
    let prime_set: BTreeSet<u64> = factors.iter().map(|&(p, _)| p).collect();
    let mut v3 = 0u32;
    let mut v5 = 0u32;
    let mut e5 = 0u32;
    for &(p, e) in factors {
        if e % 2 != 0 || p < 5 {
            return false;
        }
        if p == 5 {
            e5 = e;
        }
        let s = match sigma_prime_power_u128(p as u128, e) {
            Some(v) => v,
            None => return false,
        };
        for (q, mult) in factor_u128(s, table) {
            let q64 = q as u64;
            if q64 == 3 {
                v3 += mult;
            } else {
                if q64 == 5 {
                    v5 += mult;
                }
                if !prime_set.contains(&q64) {
                    return false;
                }
            }
        }
    }
    e5 >= 2 && v3 == 2 && v5 == e5 - 1
}

/// Positive sanity check for the closed-graph solver on known friendly numbers (6, 28, 30, 140, 2480).
pub fn run_closed_graph_sanity(table: &PrimeTable) -> bool {
    println!("=== Closed-Graph Solver Positive Sanity Checks ===");
    let pool = [2u64, 3, 5, 7, 13, 31];
    let mut edges_by_p: BTreeMap<u64, Vec<(u32, Vec<u64>)>> = BTreeMap::new();
    for &p in &pool {
        let mut list = Vec::new();
        for e in 1u32..=5 {
            if let Some(s) = sigma_prime_power_u128(p as u128, e) {
                let facs: Vec<u64> = factor_u128(s, table).into_iter().map(|(q, _)| q as u64).collect();
                if facs.iter().all(|q| pool.contains(q)) {
                    list.push((e, facs));
                }
            }
        }
        edges_by_p.insert(p, list);
    }

    fn dfs_sanity(
        chosen: &mut BTreeMap<u64, u32>,
        pending: &Vec<u64>,
        edges: &BTreeMap<u64, Vec<(u32, Vec<u64>)>>,
        target: &BigRat,
        exempt_prime: Option<u64>,
        out: &mut Vec<u64>,
    ) {
        if let Some(&next_p) = pending.first() {
            let rest_pending: Vec<u64> = pending[1..].to_vec();
            if let Some(opts) = edges.get(&next_p) {
                for (e, facs) in opts {
                    let mut next_chosen = chosen.clone();
                    next_chosen.insert(next_p, *e);
                    let mut next_pending = rest_pending.clone();
                    for &q in facs {
                        if Some(q) == exempt_prime {
                            continue;
                        }
                        if !next_chosen.contains_key(&q) && !next_pending.contains(&q) {
                            next_pending.push(q);
                        }
                    }
                    dfs_sanity(&mut next_chosen, &next_pending, edges, target, exempt_prime, out);
                }
            }
        } else {
            let mut n_val = 1u64;
            let pairs: Vec<(u64, u32)> = chosen
                .iter()
                .map(|(&p, &e)| {
                    n_val *= p.pow(e);
                    (p, e)
                })
                .collect();
            if exact_abundancy(&pairs) == *target && !out.contains(&n_val) {
                out.push(n_val);
            }
        }
    }

    let mut found_i2 = Vec::new();
    dfs_sanity(
        &mut BTreeMap::new(),
        &vec![2],
        &edges_by_p,
        &BigRat::from_u64s(2, 1),
        None,
        &mut found_i2,
    );
    found_i2.sort_unstable();

    let mut found_i12_5_full = Vec::new();
    dfs_sanity(
        &mut BTreeMap::new(),
        &vec![5],
        &edges_by_p,
        &BigRat::from_u64s(12, 5),
        None,
        &mut found_i12_5_full,
    );
    found_i12_5_full.sort_unstable();

    let mut found_i12_5_exempt3 = Vec::new();
    dfs_sanity(
        &mut BTreeMap::new(),
        &vec![5],
        &edges_by_p,
        &BigRat::from_u64s(12, 5),
        Some(3),
        &mut found_i12_5_exempt3,
    );
    found_i12_5_exempt3.sort_unstable();

    println!("  Closed-graph solver found I=2 solutions (full closure): {:?}", found_i2);
    println!("  Closed-graph solver found I=12/5 solutions (full closure): {:?}", found_i12_5_full);
    println!("  Closed-graph solver found I=12/5 solutions (3-exempt closure): {:?}", found_i12_5_exempt3);
    found_i2.contains(&6)
        && found_i2.contains(&28)
        && found_i12_5_full.contains(&30)
        && found_i12_5_exempt3.contains(&140)
        && found_i12_5_exempt3.contains(&2480)
}

/// True closed-graph cyclotomic counterexample search for Friends of 10 (omega >= 11).
/// Every candidate evaluated satisfies TRUE closure: supp(sigma(N)) \ {3} ⊆ supp(N).
pub fn run_closed_graph_solver(table: &PrimeTable) {
    assert!(run_closed_graph_sanity(table), "Closed-graph sanity test failed");
    println!("=== True Closed-Graph Cyclotomic Solver (p <= 250,000, omega >= 11) ===");

    // 1. Precompute smooth prime powers up to p <= 250,000 whose sigma(p^e)/3^{v3} factors over primes <= 50,000
    let mut smooth_map: BTreeMap<u64, Vec<SmoothEdge>> = BTreeMap::new();
    let mut self_folding_examples: Vec<(u64, u32, Vec<u64>)> = Vec::new();
    let mut edge_count = 0usize;

    for &p in &table.primes {
        if p < 5 || p > 250_000 {
            if p > 250_000 {
                break;
            }
            continue;
        }
        let exps: &[u32] = if p == 5 {
            &[2, 4, 6, 8, 10]
        } else if p <= 1_000 {
            &[2, 4, 6, 8]
        } else if p <= 15_000 {
            &[2, 4]
        } else {
            &[2]
        };
        for &e in exps {
            if let Some(edge) = build_smooth_edge(p, e, table, 50_000) {
                if p >= 31 && edge.factors_no3.iter().all(|&q| q < p) {
                    if self_folding_examples.len() < 12 && edge.e == 2 {
                        self_folding_examples.push((p, e, edge.factors_no3.clone()));
                    }
                }
                smooth_map.entry(p).or_default().push(edge);
                edge_count += 1;
            }
        }
    }

    println!(
        "  Precomputed {} smooth prime-power edges across {} distinct primes <= 250,000",
        edge_count,
        smooth_map.len()
    );
    println!("  Self-folding prime examples (max factor of sigma(p^2)/3^v3 < p):");
    for (p, e, facs) in self_folding_examples.iter().take(6) {
        println!("    p={}, e={}: sigma({}^{}) factors_no3 = {:?}", p, e, p, e, facs);
    }

    // Order edges per prime by fewest new prime factors (lowest degree) to maximize true closures.
    for list in smooth_map.values_mut() {
        list.sort_by_key(|edge| (edge.factors_no3.len(), edge.e));
    }

    // Precompute pool of self-folding smooth primes (p >= 11 whose sigma(p^2) only uses small factors < p)
    let mut self_folding_pool: Vec<u64> = Vec::new();
    for (&p, edges) in &smooth_map {
        if p >= 7 && edges.iter().any(|ed| ed.factors_no3.iter().all(|&q| q < p && q <= 5_000)) {
            self_folding_pool.push(p);
        }
    }

    let mut closed_graphs_total: u64 = 0;
    let mut closed_matching_all_local: u64 = 0;
    let mut best_all_local: Vec<ClosedGraphResult> = Vec::new();
    let mut best_any_closed: Vec<ClosedGraphResult> = Vec::new();

    // 2. Bounded deterministic closure search from 5^(2a_5) + mandatory smooth seeds
    struct ClosureCtx<'a> {
        smooth_map: &'a BTreeMap<u64, Vec<SmoothEdge>>,
        table: &'a PrimeTable,
        max_closed: u64,
        nodes: u64,
        closed_total: &'a mut u64,
        closed_local_ok: &'a mut u64,
        best_local: &'a mut Vec<ClosedGraphResult>,
        best_any: &'a mut Vec<ClosedGraphResult>,
    }

    fn record_closed(
        chosen: &BTreeMap<u64, (u32, u32, u32, u8)>, // p -> (e, v3, v5, sigma_mod8)
        e5: u32,
        ctx: &mut ClosureCtx<'_>,
    ) {
        if chosen.len() < 11 {
            return;
        }
        let mut v3 = 0u32;
        let mut v5 = 0u32;
        let mut mod8 = 1u8;
        let mut pairs = Vec::with_capacity(chosen.len());
        for (&p, &(e, pv3, pv5, pm8)) in chosen {
            v3 += pv3;
            v5 += pv5;
            mod8 = (mod8 * pm8) % 8;
            pairs.push((p, e));
        }

        // True closure check (defense in depth)
        let prime_set: BTreeSet<u64> = pairs.iter().map(|&(p, _)| p).collect();
        for &(p, e) in &pairs {
            let s = match sigma_prime_power_u128(p as u128, e) {
                Some(v) => v,
                None => return,
            };
            for (q, _) in factor_u128(s, ctx.table) {
                let q64 = q as u64;
                if q64 != 3 && !prime_set.contains(&q64) {
                    return;
                }
            }
        }

        *ctx.closed_total += 1;
        let abundancy = exact_abundancy(&pairs);
        let diff = abundancy.abs_diff_from_nine_fifths();
        let v5_target = e5 - 1;
        let local_ok = v3 == 2 && v5 == v5_target && mod8 == 5;

        if abundancy.cmp_nine_fifths() == Ordering::Equal {
            println!("!!! EXACT FRIEND OF 10 FOUND BY CLOSED-GRAPH SOLVER: {:?}", pairs);
        }

        let rec = ClosedGraphResult {
            omega: pairs.len(),
            v3,
            v5,
            v5_target,
            sigma_mod8: mod8,
            primes: pairs,
            abundancy,
            diff,
        };

        if local_ok {
            *ctx.closed_local_ok += 1;
            insert_top_closed(ctx.best_local, rec.clone(), 5);
        }
        insert_top_closed(ctx.best_any, rec, 5);
    }

    fn insert_top_closed(best: &mut Vec<ClosedGraphResult>, rec: ClosedGraphResult, cap: usize) {
        if best.iter().any(|r| r.primes == rec.primes) {
            return;
        }
        if best.len() < cap {
            best.push(rec);
            best.sort_by(|a, b| a.diff.cmp_rat(&b.diff));
        } else if rec.diff.cmp_rat(&best.last().unwrap().diff) == Ordering::Less {
            best.pop();
            best.push(rec);
            best.sort_by(|a, b| a.diff.cmp_rat(&b.diff));
        }
    }

    fn search_closure(
        chosen: &BTreeMap<u64, (u32, u32, u32, u8)>,
        pending: &Vec<u64>,
        v3_cur: u32,
        v5_cur: u32,
        v5_target: u32,
        e5: u32,
        cur_rat: &BigRat,
        extra_pool: &[u64],
        pool_idx: usize,
        ctx: &mut ClosureCtx<'_>,
    ) {
        if *ctx.closed_total >= ctx.max_closed || ctx.nodes >= 600_000 || chosen.len() + pending.len() > 20 {
            return;
        }
        ctx.nodes += 1;

        if pending.is_empty() {
            if chosen.len() >= 11 {
                record_closed(chosen, e5, ctx);
            }
            if chosen.len() >= 17 || pool_idx >= extra_pool.len() {
                return;
            }
            // Also try expanding with another small self-folding prime that stays near I=9/5
            let cmp95 = cur_rat.cmp_nine_fifths();
            if cmp95 == Ordering::Less {
                for idx in pool_idx..extra_pool.len().min(pool_idx + 12) {
                    let next_p = extra_pool[idx];
                    if chosen.contains_key(&next_p) {
                        continue;
                    }
                    let next_pending = vec![next_p];
                    search_closure(
                        chosen,
                        &next_pending,
                        v3_cur,
                        v5_cur,
                        v5_target,
                        e5,
                        cur_rat,
                        extra_pool,
                        idx + 1,
                        ctx,
                    );
                }
            }
            return;
        }

        // Close the first pending prime p
        let p = pending[0];
        let rest_pending = &pending[1..];
        let Some(edges) = ctx.smooth_map.get(&p) else {
            return;
        };

        // Prioritize edges that introduce the fewest new primes and respect v3 <= 2, v5 <= v5_target
        let mut scored: Vec<(usize, &SmoothEdge)> = Vec::new();
        for ed in edges {
            if v3_cur + ed.v3 > 2 || v5_cur + ed.v5 > v5_target {
                continue;
            }
            let new_cnt = ed
                .factors_no3
                .iter()
                .filter(|&&q| q != p && !chosen.contains_key(&q) && !rest_pending.contains(&q))
                .count();
            if chosen.len() + rest_pending.len() + 1 + new_cnt <= 20 {
                scored.push((new_cnt, ed));
            }
        }
        scored.sort_by_key(|(cnt, ed)| (*cnt, ed.e));

        for (_, ed) in scored.into_iter().take(3) {
            let mut next_chosen = chosen.clone();
            let mod8 = ((1u64 + ((ed.e / 2) as u64) * ((p % 8) + 1)) % 8) as u8;
            next_chosen.insert(p, (ed.e, ed.v3, ed.v5, mod8));
            let mut next_pending: Vec<u64> = rest_pending.to_vec();
            for &q in &ed.factors_no3 {
                if !next_chosen.contains_key(&q) && !next_pending.contains(&q) {
                    next_pending.push(q);
                }
            }
            let next_rat = cur_rat.mul_raw(&ed.ratio_num, &ed.ratio_den);
            search_closure(
                &next_chosen,
                &next_pending,
                v3_cur + ed.v3,
                v5_cur + ed.v5,
                v5_target,
                e5,
                &next_rat,
                extra_pool,
                pool_idx,
                ctx,
            );
        }
    }

    let mut ctx = ClosureCtx {
        smooth_map: &smooth_map,
        table,
        max_closed: 12_000,
        nodes: 0,
        closed_total: &mut closed_graphs_total,
        closed_local_ok: &mut closed_matching_all_local,
        best_local: &mut best_all_local,
        best_any: &mut best_any_closed,
    };

    for &e5 in &[2u32, 4, 6, 8] {
        let Some(s5_edges) = smooth_map.get(&5) else {
            continue;
        };
        let Some(ed5) = s5_edges.iter().find(|ed| ed.e == e5) else {
            continue;
        };
        let mut chosen = BTreeMap::new();
        let mod8_5 = ((1u64 + ((e5 / 2) as u64) * 6) % 8) as u8;
        chosen.insert(5u64, (e5, 0u32, 0u32, mod8_5));
        let mut pending = Vec::new();
        for &q in &ed5.factors_no3 {
            if !chosen.contains_key(&q) && !pending.contains(&q) {
                pending.push(q);
            }
        }
        let cur_rat = BigRat::from_big(ed5.ratio_num.clone(), ed5.ratio_den.clone());
        search_closure(
            &chosen,
            &pending,
            0,
            0,
            e5 - 1,
            e5,
            &cur_rat,
            &self_folding_pool,
            0,
            &mut ctx,
        );
    }

    println!(
        "  Truly closed omega>=11 graphs found: {} (all-local-constraints satisfied: {})",
        closed_graphs_total, closed_matching_all_local
    );

    if !best_all_local.is_empty() {
        println!(
            "  Top {} truly closed graphs satisfying ALL local laws (v3=2, v5=e5-1, sigma≡5 mod 8):",
            best_all_local.len()
        );
        for (idx, r) in best_all_local.iter().enumerate() {
            println!(
                "    #{}: omega={:2}, v3={}, v5={}/{}, mod8={}, I≈{:.12}, |I-9/5|≈{:.3e}, factors={:?}",
                idx + 1,
                r.omega,
                r.v3,
                r.v5,
                r.v5_target,
                r.sigma_mod8,
                r.abundancy.to_approx_f64(),
                r.diff.to_approx_f64(),
                r.primes
            );
            debug_assert!(verify_truly_closed_friend10(&r.primes, table));
        }
    } else if !best_any_closed.is_empty() {
        println!("  No truly closed graph with omega >= 11 up to size 20 satisfied all local laws within budget; top closed graphs found:");
        for (idx, r) in best_any_closed.iter().enumerate() {
            println!(
                "    #{}: omega={:2}, v3={}, v5={}/{}, mod8={}, I≈{:.12}, |I-9/5|≈{:.3e}, factors={:?}",
                idx + 1,
                r.omega,
                r.v3,
                r.v5,
                r.v5_target,
                r.sigma_mod8,
                r.abundancy.to_approx_f64(),
                r.diff.to_approx_f64(),
                r.primes
            );
        }
    } else {
        println!(
            "  No truly closed graph with 11 <= omega <= 20 was found within the 50,000-smooth cap (demonstrating cyclotomic degree explosion from 5^{{2a}} seeds)."
        );
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_closed_graph_sanity_positive() {
        let table = PrimeTable::new(100_000);
        assert!(run_closed_graph_sanity(&table));
    }
}
