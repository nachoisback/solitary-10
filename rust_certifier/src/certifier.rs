use std::cmp::Ordering;
use std::collections::{BTreeMap, HashMap, HashSet};
use std::fs;
use std::io::Write;
use std::path::Path;
use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering as AtomicOrdering};
use std::sync::{Arc, Condvar, Mutex, OnceLock, RwLock};
use std::time::{Duration, Instant};

use crate::arith::{
    add_mod_u128, exact_prime_power_root_above_20k, factor_u128, iroot_u128, is_prime_u128,
    is_prime_u64, is_probable_prime_u128, mul_mod_u128, mult_order_prime_with_facs,
    profile_slow_enabled, sigma_prime_power_big, sigma_prime_power_u128,
    vp_pow_minus_one_checked, vp_sigma_prime_power, vp_u128, PrimeTable, SORENSON_WEBSTER_LIMIT,
};
use crate::bigint::{BigRat, BigUint};

const FAST_CMP_BAND: f64 = 1e-8;

#[inline]
pub fn fast_cmp_nine_fifths(val: f64) -> Option<Ordering> {
    if !val.is_finite() {
        return None;
    }
    if val > 1.8 + FAST_CMP_BAND {
        Some(Ordering::Greater)
    } else if val < 1.8 - FAST_CMP_BAND {
        Some(Ordering::Less)
    } else {
        None
    }
}

#[inline]
fn sigma_ratio_f64(p: u128, exp: u32) -> f64 {
    if p > (1u128 << 50) {
        return f64::NAN;
    }
    let inv = 1.0 / (p as f64);
    let mut sum = 1.0f64;
    let mut term = inv;
    for _ in 1..=exp.min(28) {
        sum += term;
        term *= inv;
        if term < 1e-16 {
            break;
        }
    }
    sum
}

#[derive(Clone)]
pub struct MagnitudeBound {
    pub exp10: u32,
    pub limit: BigUint,
    pub log10_limit: f64,
}

impl MagnitudeBound {
    pub fn new(exp10: u32) -> Self {
        Self {
            exp10,
            limit: BigUint::from_u64(10).pow_u32(exp10),
            log10_limit: exp10 as f64,
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum PrimeState {
    Fixed(u32), // even exponent 2a >= 2
    Free {
        min_e: u32,      // lower bound on even exponent 2a >= min_e
        forbid_v5: bool, // proved 5 ∤ sigma(p^{2a})
        forced_v5: bool, // proved 5 ∣ sigma(p^{2a}), so 2a >= 4 and Phi_5(p)/5 divides N
    },
}

impl PrimeState {
    fn free(min_e: u32) -> Self {
        Self::Free {
            min_e,
            forbid_v5: false,
            forced_v5: false,
        }
    }
}

#[derive(Default, Clone, Debug)]
pub struct CertStats {
    pub nodes_visited: u64,
    pub pruned_upper_bound: u64,
    pub pruned_lower_bound: u64,
    pub pruned_v3: u64,
    pub pruned_v5: u64,
    pub pruned_mod8: u64,
    pub pruned_forced_overflow: u64,
    pub pruned_order_closure: u64,
    pub pruned_prime_cap: u64,
    pub pruned_magnitude: u64,
    pub uncertified_leaves: u64,
    pub solutions_found: u64,
}

impl CertStats {
    pub fn merge(&mut self, other: &Self) {
        self.nodes_visited += other.nodes_visited;
        self.pruned_upper_bound += other.pruned_upper_bound;
        self.pruned_lower_bound += other.pruned_lower_bound;
        self.pruned_v3 += other.pruned_v3;
        self.pruned_v5 += other.pruned_v5;
        self.pruned_mod8 += other.pruned_mod8;
        self.pruned_forced_overflow += other.pruned_forced_overflow;
        self.pruned_order_closure += other.pruned_order_closure;
        self.pruned_prime_cap += other.pruned_prime_cap;
        self.pruned_magnitude += other.pruned_magnitude;
        self.uncertified_leaves += other.uncertified_leaves;
        self.solutions_found += other.solutions_found;
    }
}

#[derive(Clone)]
struct SearchState {
    target_omega: usize,
    max_c5_global: usize,
    primes: BTreeMap<u128, PrimeState>, // all p >= 5, ordered
    cursor: u64,                        // smallest candidate for next unforced prime
    v3_fixed: u32,
    v5_fixed: u32,
    v5_target: Option<u32>, // 2 * a_5 - 1 once 5's exponent is fixed
    sigma_mod8_fixed: u8,   // product of sigma(p^e) mod 8 over Fixed primes
}

impl SearchState {
    fn remaining_slots(&self) -> usize {
        self.target_omega - self.primes.len()
    }

    fn count_1mod125_total(&self) -> usize {
        self.primes
            .iter()
            .filter(|(&p, _)| p != 5 && p % 125 == 1)
            .count()
    }

    fn count_1mod25_total(&self) -> usize {
        self.primes
            .iter()
            .filter(|(&p, _)| p != 5 && p % 25 == 1)
            .count()
    }

    fn count_1mod5_total(&self) -> usize {
        self.primes
            .iter()
            .filter(|(&p, _)| p != 5 && p % 5 == 1)
            .count()
    }

    fn min_new_1mod5(&self) -> Option<usize> {
        let rem = self.remaining_slots();
        let t5 = match self.v5_target {
            Some(t) => t as usize,
            None => return Some(0),
        };
        let c5_cur = self.count_1mod5_total();
        let c25_cur = self.count_1mod25_total();
        let c125_cur = self.count_1mod125_total();
        for d in 0..=rem {
            let c5_tot = c5_cur + d;
            if c5_tot > self.max_c5_global {
                break;
            }
            let c5_cap = c5_tot.saturating_sub(1);
            let existing_cap: usize = self
                .primes
                .iter()
                .filter(|(&q, &pst)| {
                    q != 5 && q % 5 == 1 && matches!(pst, PrimeState::Free { forbid_v5: false, .. })
                })
                .map(|(&q, _)| {
                    let cap25 = 1 + c25_cur + d - usize::from(q % 25 == 1);
                    let cap125 = 2 + c125_cur + d - usize::from(q % 125 == 1);
                    c5_cap.min(cap25).min(cap125)
                })
                .sum();
            let new_cap: usize = if d == 0 {
                0
            } else {
                d * c5_cap.min(c25_cur + d).min(1 + c125_cur + d)
            };
            if (self.v5_fixed as usize) + existing_cap + new_cap >= t5 {
                return Some(d);
            }
        }
        None
    }

    fn smallest_unused_primes_typed(
        &self,
        d_1mod5: usize,
        start_cursor: u64,
        table: &PrimeTable,
    ) -> Option<Vec<u64>> {
        let rem = self.remaining_slots();
        let mut out = Vec::with_capacity(rem);
        if rem == 0 {
            return Some(out);
        }
        let last_tbl = *table.primes.last().unwrap_or(&0);
        if d_1mod5 > 0 {
            let mut idx = if start_cursor <= last_tbl {
                table.prime_index_ge(start_cursor)
            } else {
                table.primes.len()
            };
            while out.len() < d_1mod5 && idx < table.primes.len() {
                let p = table.primes[idx];
                if p % 5 == 1 && !self.primes.contains_key(&(p as u128)) {
                    out.push(p);
                }
                idx += 1;
            }
            let mut cand = last_tbl.max(start_cursor).saturating_add(1) | 1;
            while out.len() < d_1mod5 {
                cand = table.next_prime_ge_checked(cand)?;
                if cand % 5 == 1 && !self.primes.contains_key(&(cand as u128)) {
                    out.push(cand);
                }
                cand = cand.checked_add(2)?;
            }
        }
        let mut idx2 = if start_cursor <= last_tbl {
            table.prime_index_ge(start_cursor)
        } else {
            table.primes.len()
        };
        while out.len() < rem && idx2 < table.primes.len() {
            let p = table.primes[idx2];
            if !self.primes.contains_key(&(p as u128)) && !out[..d_1mod5].contains(&p) {
                out.push(p);
            }
            idx2 += 1;
        }
        let mut cand2 = if idx2 >= table.primes.len() {
            last_tbl.saturating_add(2).max(start_cursor)
        } else {
            start_cursor
        };
        while out.len() < rem {
            cand2 = table.next_prime_ge_checked(cand2)?;
            if !self.primes.contains_key(&(cand2 as u128)) && !out[..d_1mod5].contains(&cand2) {
                out.push(cand2);
            }
            cand2 = cand2.checked_add(2)?;
        }
        Some(out)
    }

    fn fast_lb_f64(&self) -> f64 {
        let mut prod = 1.0f64;
        for (&p, &st) in &self.primes {
            let e = match st {
                PrimeState::Fixed(e) => e,
                PrimeState::Free { min_e, .. } => min_e,
            };
            prod *= sigma_ratio_f64(p, e);
        }
        prod
    }

    fn fast_base_ub_f64(&self) -> f64 {
        let mut prod = 1.0f64;
        for (&p, &st) in &self.primes {
            match st {
                PrimeState::Fixed(e) => prod *= sigma_ratio_f64(p, e),
                PrimeState::Free { .. } => {
                    if p > (1u128 << 50) {
                        return f64::NAN;
                    }
                    prod *= (p as f64) / ((p - 1) as f64);
                }
            }
        }
        prod
    }

    fn fast_ub_f64(&self, d_1mod5: usize, table: &PrimeTable) -> Option<f64> {
        let mut prod = self.fast_base_ub_f64();
        if !prod.is_finite() {
            return Some(f64::NAN);
        }
        if self.remaining_slots() > 0 {
            for q in self.smallest_unused_primes_typed(d_1mod5, self.cursor, table)? {
                prod *= (q as f64) / ((q - 1) as f64);
            }
        }
        Some(prod)
    }

    fn upper_bound(&self, d_1mod5: usize, table: &PrimeTable) -> Option<BigRat> {
        let mut rat = BigRat::one();
        for (&p, &st) in &self.primes {
            match st {
                PrimeState::Fixed(e) => {
                    let s = sigma_prime_power_big(p, e);
                    let d = BigUint::from_u128(p).pow_u32(e);
                    rat = rat.mul_raw(&s, &d);
                }
                PrimeState::Free { .. } => {
                    rat = rat.mul_u128s_raw(p, p - 1);
                }
            }
        }
        if self.remaining_slots() > 0 {
            for q in self.smallest_unused_primes_typed(d_1mod5, self.cursor, table)? {
                rat = rat.mul_u64s_raw(q, q - 1);
            }
        }
        Some(rat)
    }

    fn lower_bound(&self) -> BigRat {
        let mut rat = BigRat::one();
        for (&p, &st) in &self.primes {
            let e = match st {
                PrimeState::Fixed(e) => e,
                PrimeState::Free { min_e, .. } => min_e,
            };
            let s = sigma_prime_power_big(p, e);
            let d = BigUint::from_u128(p).pow_u32(e);
            rat = rat.mul_raw(&s, &d);
        }
        rat
    }

    fn all_fixed(&self) -> bool {
        self.remaining_slots() == 0
            && self
                .primes
                .values()
                .all(|st| matches!(st, PrimeState::Fixed(_)))
    }
}

fn exceeds_magnitude_bound(
    st: &SearchState,
    mag: &MagnitudeBound,
    table: &PrimeTable,
) -> Option<bool> {
    let rem_primes = st.smallest_unused_primes_typed(0, st.cursor, table)?;
    let has_fourth_ge11 = st.primes.iter().any(|(&p, &pst)| {
        p >= 11
            && match pst {
                PrimeState::Fixed(e) => e >= 4,
                PrimeState::Free { min_e, .. } => min_e >= 4,
            }
    });
    let bonus_r = if has_fourth_ge11 {
        None
    } else {
        let min_free = st
            .primes
            .iter()
            .filter_map(|(&p, &pst)| match pst {
                PrimeState::Free { .. } if p >= 11 => Some(p),
                _ => None,
            })
            .min();
        let min_rem = rem_primes.iter().copied().filter(|&q| q >= 11).min().map(|q| q as u128);
        match (min_free, min_rem) {
            (Some(a), Some(b)) => Some(a.min(b)),
            (Some(a), None) => Some(a),
            (None, Some(b)) => Some(b),
            (None, None) => None,
        }
    };

    let mut log10_lb = 0.0f64;
    for (&p, &pst) in &st.primes {
        let e = match pst {
            PrimeState::Fixed(e) => e,
            PrimeState::Free { min_e, .. } => min_e,
        };
        log10_lb += (e as f64) * (p as f64).log10();
    }
    for &q in &rem_primes {
        log10_lb += 2.0 * (q as f64).log10();
    }
    if let Some(r) = bonus_r {
        log10_lb += 2.0 * (r as f64).log10();
    }

    if log10_lb > mag.log10_limit + 1e-5 {
        return Some(true);
    }
    if log10_lb < mag.log10_limit - 1e-5 {
        return Some(false);
    }

    let mut prod = BigUint::one();
    for (&p, &pst) in &st.primes {
        let e = match pst {
            PrimeState::Fixed(e) => e,
            PrimeState::Free { min_e, .. } => min_e,
        };
        prod = prod.mul(&BigUint::from_u128(p).pow_u32(e));
        if prod > mag.limit {
            return Some(true);
        }
    }
    for &q in &rem_primes {
        prod = prod.mul(&BigUint::from_u64(q).pow_u32(2));
        if prod > mag.limit {
            return Some(true);
        }
    }
    if let Some(r) = bonus_r {
        prod = prod.mul(&BigUint::from_u128(r).pow_u32(2));
    }
    Some(prod > mag.limit)
}

fn max_feasible_c5(target_omega: usize, table: &PrimeTable) -> usize {
    if target_omega <= 1 {
        return 0;
    }
    let mut primes_1mod5 = Vec::new();
    let mut primes_other = Vec::new();
    for &p in &table.primes {
        if p <= 5 {
            continue;
        }
        if p % 5 == 1 && primes_1mod5.len() < target_omega - 1 {
            primes_1mod5.push(p);
        } else if p % 5 != 1 && primes_other.len() < target_omega - 1 {
            primes_other.push(p);
        }
        if primes_1mod5.len() >= target_omega - 1 && primes_other.len() >= target_omega - 1 {
            break;
        }
    }
    assert!(
        primes_1mod5.len() >= target_omega - 1 && primes_other.len() >= target_omega - 1,
        "PrimeTable too small for target_omega = {}",
        target_omega
    );
    for c5 in (0..=target_omega - 1).rev() {
        let mut r = BigRat::from_u64s(5, 4);
        for &p in &primes_1mod5[..c5] {
            r = r.mul_u64s_raw(p, p - 1);
        }
        for &p in &primes_other[..(target_omega - 1 - c5)] {
            r = r.mul_u64s_raw(p, p - 1);
        }
        if r.cmp_nine_fifths() == Ordering::Greater {
            return c5;
        }
    }
    0
}

#[derive(Clone)]
struct CheckpointFile {
    target_omega: usize,
    exp10: Option<u32>,
    completed_units: HashSet<usize>,
    stats: CertStats,
}

impl CheckpointFile {
    fn to_json(&self) -> String {
        let mut ids: Vec<usize> = self.completed_units.iter().copied().collect();
        ids.sort_unstable();
        let ids_str: Vec<String> = ids.iter().map(|id| id.to_string()).collect();
        let exp_str = match self.exp10 {
            Some(e) => e.to_string(),
            None => "null".to_string(),
        };
        format!(
            "{{\n  \"target_omega\": {},\n  \"exp10\": {},\n  \"completed_units\": [{}],\n  \"stats\": {{\n    \"nodes_visited\": {},\n    \"pruned_upper_bound\": {},\n    \"pruned_lower_bound\": {},\n    \"pruned_v3\": {},\n    \"pruned_v5\": {},\n    \"pruned_mod8\": {},\n    \"pruned_forced_overflow\": {},\n    \"pruned_order_closure\": {},\n    \"pruned_prime_cap\": {},\n    \"pruned_magnitude\": {},\n    \"uncertified_leaves\": {},\n    \"solutions_found\": {}\n  }}\n}}\n",
            self.target_omega,
            exp_str,
            ids_str.join(", "),
            self.stats.nodes_visited,
            self.stats.pruned_upper_bound,
            self.stats.pruned_lower_bound,
            self.stats.pruned_v3,
            self.stats.pruned_v5,
            self.stats.pruned_mod8,
            self.stats.pruned_forced_overflow,
            self.stats.pruned_order_closure,
            self.stats.pruned_prime_cap,
            self.stats.pruned_magnitude,
            self.stats.uncertified_leaves,
            self.stats.solutions_found,
        )
    }

    fn save_atomic(&self, path: &Path) -> std::io::Result<()> {
        if let Some(parent) = path.parent() {
            if !parent.as_os_str().is_empty() {
                fs::create_dir_all(parent)?;
            }
        }
        let tmp_name = format!("{}.tmp", path.display());
        let tmp_path = Path::new(&tmp_name);
        {
            let mut f = fs::File::create(tmp_path)?;
            f.write_all(self.to_json().as_bytes())?;
            f.sync_all()?;
        }
        fs::rename(tmp_path, path)?;
        Ok(())
    }

    fn load(path: &Path) -> Option<Self> {
        let s = fs::read_to_string(path).ok()?;
        fn extract_u64(src: &str, key: &str) -> Option<u64> {
            let pat = format!("\"{}\":", key);
            let pos = src.find(&pat)? + pat.len();
            let rest = src[pos..].trim_start();
            let end = rest
                .find(|c: char| !c.is_ascii_digit())
                .unwrap_or(rest.len());
            rest[..end].parse::<u64>().ok()
        }
        let target_omega = extract_u64(&s, "target_omega")? as usize;
        let exp10 = {
            let pat = "\"exp10\":";
            let pos = s.find(pat)? + pat.len();
            let rest = s[pos..].trim_start();
            if rest.starts_with("null") {
                None
            } else {
                let end = rest
                    .find(|c: char| !c.is_ascii_digit())
                    .unwrap_or(rest.len());
                Some(rest[..end].parse::<u32>().ok()?)
            }
        };
        let completed_units = {
            let pat = "\"completed_units\":";
            let pos = s.find(pat)? + pat.len();
            let open = s[pos..].find('[')? + pos + 1;
            let close = s[open..].find(']')? + open;
            let mut set = HashSet::new();
            for tok in s[open..close].split(',') {
                let t = tok.trim();
                if !t.is_empty() {
                    if let Ok(v) = t.parse::<usize>() {
                        set.insert(v);
                    }
                }
            }
            set
        };
        let stats = CertStats {
            nodes_visited: extract_u64(&s, "nodes_visited")?,
            pruned_upper_bound: extract_u64(&s, "pruned_upper_bound")?,
            pruned_lower_bound: extract_u64(&s, "pruned_lower_bound")?,
            pruned_v3: extract_u64(&s, "pruned_v3")?,
            pruned_v5: extract_u64(&s, "pruned_v5")?,
            pruned_mod8: extract_u64(&s, "pruned_mod8")?,
            pruned_forced_overflow: extract_u64(&s, "pruned_forced_overflow")?,
            pruned_order_closure: extract_u64(&s, "pruned_order_closure")?,
            pruned_prime_cap: extract_u64(&s, "pruned_prime_cap")?,
            pruned_magnitude: extract_u64(&s, "pruned_magnitude").unwrap_or(0),
            uncertified_leaves: extract_u64(&s, "uncertified_leaves")?,
            solutions_found: extract_u64(&s, "solutions_found")?,
        };
        Some(Self {
            target_omega,
            exp10,
            completed_units,
            stats,
        })
    }
}

struct UnitControl {
    unit_id: usize,
    remaining: AtomicUsize,
    unit_stats: Mutex<CertStats>,
}

struct WorkItem {
    st: SearchState,
    depth: usize,
    ctrl: Arc<UnitControl>,
}

struct CheckpointTracker<'a> {
    path: Option<&'a Path>,
    data: CheckpointFile,
    done_units: usize,
    total_units: usize,
    last_flush: Instant,
    start_time: Instant,
    nodes_at_start: u64,
}

struct WorkPool<'a> {
    stack: Mutex<Vec<WorkItem>>,
    stack_len: AtomicUsize,
    active_workers: AtomicUsize,
    finished: AtomicBool,
    cv: Condvar,
    max_queued: usize,
    tracker: Mutex<CheckpointTracker<'a>>,
    total_stats: Mutex<CertStats>,
}

impl<'a> WorkPool<'a> {
    fn try_push_child(&self, st: SearchState, depth: usize, ctrl: &Arc<UnitControl>) -> bool {
        if self.stack_len.load(AtomicOrdering::Relaxed) >= self.max_queued {
            return false;
        }
        ctrl.remaining.fetch_add(1, AtomicOrdering::AcqRel);
        {
            let mut guard = self.stack.lock().unwrap();
            guard.push(WorkItem {
                st,
                depth,
                ctrl: ctrl.clone(),
            });
            self.stack_len.fetch_add(1, AtomicOrdering::Relaxed);
        }
        self.cv.notify_one();
        true
    }

    fn on_unit_done(&self, unit_id: usize, unit_stats: &CertStats, target_omega: usize) {
        {
            let mut tot = self.total_stats.lock().unwrap();
            tot.merge(unit_stats);
        }
        let mut tr = self.tracker.lock().unwrap();
        if tr.data.completed_units.insert(unit_id) {
            tr.data.stats.merge(unit_stats);
            tr.done_units += 1;
        }
        let done = tr.done_units;
        let tot_u = tr.total_units;
        let report_step = (tot_u / 10).max(1);
        let flush_due = tr.last_flush.elapsed() >= Duration::from_secs(10) || done == tot_u;
        if flush_due {
            if let Some(p) = tr.path {
                if let Err(e) = tr.data.save_atomic(p) {
                    eprintln!("  [checkpoint warn] failed to write {}: {}", p.display(), e);
                }
            }
            tr.last_flush = Instant::now();
        }
        if target_omega >= 9 && (done % report_step == 0 || done == tot_u || flush_due) {
            let elapsed = tr.start_time.elapsed().as_secs_f64();
            let nodes_now = tr.data.stats.nodes_visited.saturating_sub(tr.nodes_at_start);
            let pct = 100.0 * (done as f64) / (tot_u.max(1) as f64);
            eprintln!(
                "  [omega={}] units {}/{} ({:.1}%), elapsed {:.1}s, new_nodes={} ({:.2}M/s)",
                target_omega,
                done,
                tot_u,
                pct,
                elapsed,
                nodes_now,
                if elapsed > 0.0 {
                    (nodes_now as f64) / (elapsed * 1e6)
                } else {
                    0.0
                }
            );
        }
    }
}

fn certify_omega_internal(
    target_omega: usize,
    mag: Option<&MagnitudeBound>,
    checkpoint_path: Option<&Path>,
    resume: bool,
    table: &PrimeTable,
) -> CertStats {
    assert!(target_omega >= 1);
    let max_c5 = max_feasible_c5(target_omega, table);
    let max_v5 = max_c5 * max_c5.saturating_sub(1);
    let max_a5 = if target_omega <= 1 {
        1
    } else {
        (max_v5 + 1) / 2
    };
    let a5_exps: Vec<u32> = (1..=max_a5 as u32).map(|a| 2 * a).collect();

    let (_, unproved_before) = crate::arith::large_prime_stats();
    let mut preamble_stats = CertStats::default();
    let mut work_items: Vec<SearchState> = Vec::new();

    for e5 in a5_exps {
        let mut st = SearchState {
            target_omega,
            max_c5_global: max_c5,
            primes: BTreeMap::new(),
            cursor: 7,
            v3_fixed: 0,
            v5_fixed: 0,
            v5_target: None,
            sigma_mod8_fixed: 1,
        };
        st.primes.insert(5, PrimeState::free(2));
        if apply_fix_prime(&mut st, 5, e5, table, mag, &mut preamble_stats) {
            if target_omega >= 8 && st.remaining_slots() >= 2 {
                let mut level1 = Vec::new();
                if expand_one_level(&st, table, &mut preamble_stats, &mut level1) {
                    for s1 in level1 {
                        if let Some(m) = mag {
                            if exceeds_magnitude_bound(&s1, m, table) == Some(true) {
                                preamble_stats.pruned_magnitude += 1;
                                continue;
                            }
                        }
                        if s1.remaining_slots() >= 2
                            && compute_base_ub(&s1).cmp_nine_fifths() == Ordering::Less
                        {
                            let mut level2 = Vec::new();
                            if expand_one_level(&s1, table, &mut preamble_stats, &mut level2) {
                                if target_omega >= 9 {
                                    for s2 in level2 {
                                        if let Some(m) = mag {
                                            if exceeds_magnitude_bound(&s2, m, table) == Some(true) {
                                                preamble_stats.pruned_magnitude += 1;
                                                continue;
                                            }
                                        }
                                        if s2.remaining_slots() >= 2
                                            && compute_base_ub(&s2).cmp_nine_fifths()
                                                == Ordering::Less
                                        {
                                            if !expand_one_level(
                                                &s2,
                                                table,
                                                &mut preamble_stats,
                                                &mut work_items,
                                            ) {
                                                work_items.push(s2);
                                            }
                                        } else {
                                            work_items.push(s2);
                                        }
                                    }
                                } else {
                                    work_items.extend(level2);
                                }
                                continue;
                            }
                        }
                        work_items.push(s1);
                    }
                    continue;
                }
            }
            work_items.push(st);
        }
    }

    let exp10_opt = mag.map(|m| m.exp10);
    let mut loaded_ckpt = None;
    if resume {
        if let Some(p) = checkpoint_path {
            if let Some(ckpt) = CheckpointFile::load(p) {
                if ckpt.target_omega == target_omega && ckpt.exp10 == exp10_opt {
                    eprintln!(
                        "  [resume omega={}] loaded checkpoint {} ({}/{} units done, nodes={})",
                        target_omega,
                        p.display(),
                        ckpt.completed_units.len(),
                        work_items.len(),
                        ckpt.stats.nodes_visited
                    );
                    loaded_ckpt = Some(ckpt);
                }
            }
        }
    }

    let initial_ckpt = match loaded_ckpt {
        Some(c) => c,
        None => CheckpointFile {
            target_omega,
            exp10: exp10_opt,
            completed_units: HashSet::new(),
            stats: preamble_stats.clone(),
        },
    };
    let nodes_at_start = initial_ckpt.stats.nodes_visited;
    let total_units = work_items.len();
    let done_units_init = initial_ckpt.completed_units.len();

    let mut stack_vec = Vec::new();
    for (unit_id, st) in work_items.into_iter().enumerate() {
        if initial_ckpt.completed_units.contains(&unit_id) {
            continue;
        }
        let ctrl = Arc::new(UnitControl {
            unit_id,
            remaining: AtomicUsize::new(1),
            unit_stats: Mutex::new(CertStats::default()),
        });
        stack_vec.push(WorkItem { st, depth: 0, ctrl });
    }
    // Reverse so unit 0 (e5=2) is popped first from LIFO Vec
    stack_vec.reverse();

    if stack_vec.is_empty() {
        let mut total = initial_ckpt.stats;
        let (_, unproved_after) = crate::arith::large_prime_stats();
        total.uncertified_leaves += unproved_after.saturating_sub(unproved_before);
        return total;
    }

    let num_threads = std::thread::available_parallelism()
        .map(|n| n.get())
        .unwrap_or(8);
    let init_len = stack_vec.len();
    let base_stats = initial_ckpt.stats.clone();
    let pool = WorkPool {
        stack: Mutex::new(stack_vec),
        stack_len: AtomicUsize::new(init_len),
        active_workers: AtomicUsize::new(0),
        finished: AtomicBool::new(false),
        cv: Condvar::new(),
        max_queued: num_threads * 16,
        tracker: Mutex::new(CheckpointTracker {
            path: checkpoint_path,
            data: initial_ckpt,
            done_units: done_units_init,
            total_units,
            last_flush: Instant::now(),
            start_time: Instant::now(),
            nodes_at_start,
        }),
        total_stats: Mutex::new(base_stats),
    };

    std::thread::scope(|scope| {
        let mut handles = Vec::with_capacity(num_threads);
        for tid in 0..num_threads {
            let pool_ref = &pool;
            handles.push(
                std::thread::Builder::new()
                    .name(format!("cert-w{}", tid))
                    .stack_size(16 * 1024 * 1024)
                    .spawn_scoped(scope, move || {
                        struct ActiveWorkerGuard<'a, 'b> {
                            pool: &'a WorkPool<'b>,
                            active: bool,
                        }
                        impl Drop for ActiveWorkerGuard<'_, '_> {
                            fn drop(&mut self) {
                                if self.active {
                                    self.pool
                                        .active_workers
                                        .fetch_sub(1, AtomicOrdering::AcqRel);
                                    self.pool.cv.notify_all();
                                }
                            }
                        }
                        let mut guard_w = ActiveWorkerGuard {
                            pool: pool_ref,
                            active: false,
                        };
                        loop {
                            let item_opt = {
                                let mut guard = pool_ref.stack.lock().unwrap();
                                if guard_w.active {
                                    pool_ref.active_workers.fetch_sub(1, AtomicOrdering::AcqRel);
                                    guard_w.active = false;
                                    pool_ref.cv.notify_all();
                                }
                                loop {
                                    if let Some(item) = guard.pop() {
                                        pool_ref.stack_len.fetch_sub(1, AtomicOrdering::Relaxed);
                                        pool_ref.active_workers.fetch_add(1, AtomicOrdering::AcqRel);
                                        guard_w.active = true;
                                        break Some(item);
                                    }
                                    if pool_ref.active_workers.load(AtomicOrdering::Acquire) == 0 {
                                        pool_ref.finished.store(true, AtomicOrdering::Release);
                                        pool_ref.cv.notify_all();
                                        break None;
                                    }
                                    if pool_ref.finished.load(AtomicOrdering::Acquire) {
                                        break None;
                                    }
                                    guard = pool_ref.cv.wait(guard).unwrap();
                                }
                            };
                            let Some(mut item) = item_opt else {
                                break;
                            };
                            let mut local = CertStats::default();
                            dfs_internal(
                                &mut item.st,
                                table,
                                mag,
                                Some((pool_ref, &item.ctrl, item.depth)),
                                &mut local,
                            );
                            let completed = {
                                let mut us = item.ctrl.unit_stats.lock().unwrap();
                                us.merge(&local);
                                if item.ctrl.remaining.fetch_sub(1, AtomicOrdering::AcqRel) == 1 {
                                    Some(us.clone())
                                } else {
                                    None
                                }
                            };
                            if let Some(unit_total) = completed {
                                pool_ref.on_unit_done(
                                    item.ctrl.unit_id,
                                    &unit_total,
                                    target_omega,
                                );
                            }
                        }
                    })
                    .expect("failed to spawn worker thread"),
            );
        }
        for h in handles {
            h.join().unwrap();
        }
    });

    if let Some(p) = checkpoint_path {
        let tr = pool.tracker.lock().unwrap();
        let _ = tr.data.save_atomic(p);
    }

    let mut total = pool.total_stats.into_inner().unwrap();
    let (_, unproved_after) = crate::arith::large_prime_stats();
    total.uncertified_leaves += unproved_after.saturating_sub(unproved_before);

    total
}

pub fn certify_omega(target_omega: usize, table: &PrimeTable) -> CertStats {
    certify_omega_internal(target_omega, None, None, false, table)
}

pub fn certify_omega_checkpointed(
    target_omega: usize,
    checkpoint_path: &Path,
    resume: bool,
    table: &PrimeTable,
) -> CertStats {
    certify_omega_internal(target_omega, None, Some(checkpoint_path), resume, table)
}

pub fn certify_omega_magnitude(
    target_omega: usize,
    exp10: u32,
    table: &PrimeTable,
) -> CertStats {
    let mag = MagnitudeBound::new(exp10);
    certify_omega_internal(target_omega, Some(&mag), None, false, table)
}

fn expand_one_level(
    st: &SearchState,
    table: &PrimeTable,
    stats: &mut CertStats,
    out: &mut Vec<SearchState>,
) -> bool {
    let d_1mod5 = match st.min_new_1mod5() {
        Some(d) => d,
        None => {
            stats.pruned_v5 += 1;
            return true;
        }
    };
    let base_ub_f64 = st.fast_base_ub_f64();
    let mut base_ub_cache: Option<BigRat> = None;
    let base_ub_lt = match fast_cmp_nine_fifths(base_ub_f64) {
        Some(Ordering::Less) => true,
        Some(_) => false,
        None => {
            let b = compute_base_ub(st);
            let lt = b.cmp_nine_fifths() == Ordering::Less;
            base_ub_cache = Some(b);
            lt
        }
    };
    if !base_ub_lt {
        return false;
    }
    let Some(cap) = find_prime_cap_fast(st, base_ub_f64, &mut base_ub_cache, d_1mod5, st.cursor, table) else {
        return false;
    };
    stats.nodes_visited += 1;
    let last_tbl = *table.primes.last().unwrap_or(&0);
    if cap <= last_tbl {
        let i0 = table.prime_index_ge(st.cursor);
        for &next_p in &table.primes[i0..] {
            if next_p >= cap {
                break;
            }
            if !st.primes.contains_key(&(next_p as u128)) {
                let mut child = st.clone();
                child.primes.insert(next_p as u128, PrimeState::free(2));
                child.cursor = next_p.saturating_add(2);
                out.push(child);
            }
        }
    } else {
        let mut cand = st.cursor;
        while cand < cap {
            let Some(next_p) = table.next_prime_ge_checked(cand) else {
                break;
            };
            if next_p >= cap {
                break;
            }
            if !st.primes.contains_key(&(next_p as u128)) {
                let mut child = st.clone();
                child.primes.insert(next_p as u128, PrimeState::free(2));
                child.cursor = next_p.saturating_add(2);
                out.push(child);
            }
            match next_p.checked_add(2) {
                Some(nxt) => cand = nxt,
                None => break,
            }
        }
    }
    stats.pruned_prime_cap += 1;
    true
}

fn compute_base_ub(st: &SearchState) -> BigRat {
    let mut base_ub = BigRat::one();
    for (&p, &pst) in &st.primes {
        match pst {
            PrimeState::Fixed(e) => {
                let s = sigma_prime_power_big(p, e);
                let d = BigUint::from_u128(p).pow_u32(e);
                base_ub = base_ub.mul_raw(&s, &d);
            }
            PrimeState::Free { .. } => {
                base_ub = base_ub.mul_u128s_raw(p, p - 1);
            }
        }
    }
    base_ub
}

fn phi3_div3_u128(p: u128) -> Option<u128> {
    let p2 = p.checked_mul(p)?;
    let sum = 1u128.checked_add(p)?.checked_add(p2)?;
    debug_assert_eq!(sum % 3, 0);
    Some(sum / 3)
}

fn phi5_div5_u128(p: u128) -> Option<u128> {
    let p2 = p.checked_mul(p)?;
    let p3 = p2.checked_mul(p)?;
    let p4 = p3.checked_mul(p)?;
    let sum = 1u128
        .checked_add(p)?
        .checked_add(p2)?
        .checked_add(p3)?
        .checked_add(p4)?;
    debug_assert_eq!(sum % 5, 0);
    Some(sum / 5)
}

fn phi5_sum_big_u128(p: u128) -> BigUint {
    let bp = BigUint::from_u128(p);
    let bp2 = bp.mul(&bp);
    let bp3 = bp2.mul(&bp);
    let bp4 = bp3.mul(&bp);
    BigUint::one().add(&bp).add(&bp2).add(&bp3).add(&bp4)
}

#[inline]
fn phi5_div5_big_u128(p: u128) -> BigUint {
    phi5_sum_big_u128(p).div_rem_u64(5).0
}

#[inline]
fn phi5_div5_big(p: u64) -> BigUint {
    phi5_div5_big_u128(p as u128)
}

#[inline]
fn phi5_mod_prime_u128(w: u128, q: u128) -> u128 {
    let wq = w % q;
    if wq == 1 {
        return 5 % q;
    }
    let w2 = mul_mod_u128(wq, wq, q);
    let w3 = mul_mod_u128(w2, wq, q);
    let w4 = mul_mod_u128(w2, w2, q);
    add_mod_u128(
        1,
        add_mod_u128(wq, add_mod_u128(w2, add_mod_u128(w3, w4, q), q), q),
        q,
    )
}

static PHI5_SMALL_FAC_CACHE: OnceLock<RwLock<HashMap<u128, Vec<u64>>>> = OnceLock::new();
static PHI5_CACHE_FULL: AtomicBool = AtomicBool::new(false);
const PHI5_SMALL_FAC_CACHE_CAP: usize = 100_000;

fn phi5_small_fac_cache() -> &'static RwLock<HashMap<u128, Vec<u64>>> {
    PHI5_SMALL_FAC_CACHE.get_or_init(|| RwLock::new(HashMap::with_capacity(4096)))
}

/// Cached list of primes `q <= 20_000` (`q == 1 (mod 10)`) dividing `Phi_5(w)/5`.
fn phi5_small_factors_20k(w: u128, table: &PrimeTable) -> Vec<u64> {
    if let Ok(guard) = phi5_small_fac_cache().read() {
        if let Some(cached) = guard.get(&w) {
            return cached.clone();
        }
    }
    let mut facs = Vec::new();
    for &q in &table.primes_1mod10_20k {
        if phi5_mod_prime_u128(w, q as u128) == 0 {
            facs.push(q);
        }
    }
    if !PHI5_CACHE_FULL.load(AtomicOrdering::Relaxed) {
        if let Ok(mut guard) = phi5_small_fac_cache().try_write() {
            if guard.len() < PHI5_SMALL_FAC_CACHE_CAP {
                guard.insert(w, facs.clone());
            } else {
                PHI5_CACHE_FULL.store(true, AtomicOrdering::Relaxed);
            }
        }
    }
    facs
}

#[inline]
fn is_phi5_smooth_over_plus(w: u64, s10: &[u128], extra: u64) -> bool {
    if let Some(mut r) = phi5_div5_u128(w as u128) {
        let ex = extra as u128;
        while r % ex == 0 {
            r /= ex;
        }
        for &q in s10 {
            while r % q == 0 {
                r /= q;
            }
        }
        return r == 1;
    }
    let w_u = w as u128;
    phi5_mod_prime_u128(w_u, extra as u128) == 0
        || s10.iter().any(|&q| phi5_mod_prime_u128(w_u, q) == 0)
}

#[inline]
fn is_phi5_smooth_over_plus_u128(w: u128, s10: &[u128], extra: u64) -> bool {
    if let Ok(wu) = u64::try_from(w) {
        return is_phi5_smooth_over_plus(wu, s10, extra);
    }
    let ex = extra as u128;
    if phi5_mod_prime_u128(w, ex) != 0 && !s10.iter().any(|&q| phi5_mod_prime_u128(w, q) == 0) {
        return false;
    }
    let mut big_rem = phi5_div5_big_u128(w);
    let mut div_out_u128 = |d: u128| {
        if let Ok(du) = u64::try_from(d) {
            loop {
                let (quo, r) = big_rem.div_rem_u64(du);
                if r == 0 {
                    big_rem = quo;
                } else {
                    break;
                }
            }
        } else {
            let db = BigUint::from_u128(d);
            loop {
                let (quo, r) = big_rem.div_rem(&db);
                if r.is_zero() {
                    big_rem = quo;
                } else {
                    break;
                }
            }
        }
    };
    div_out_u128(ex);
    for &q in s10 {
        div_out_u128(q);
    }
    big_rem.is_one()
}

struct Rem2WindowFilter {
    d_lb_hi: f64,
    d_ub_lo: f64,
    d_1mod5: usize,
    require_either_5witness_s10: Option<Vec<u128>>,
    require_both_5witness: bool,
    need_any_1mod125: bool,
}

impl Rem2WindowFilter {
    fn new(
        base_lb: &BigRat,
        base_ub: &BigRat,
        d_1mod5: usize,
        require_either_5witness_s10: Option<Vec<u128>>,
        require_both_5witness: bool,
        need_any_1mod125: bool,
    ) -> Option<Self> {
        let lhs_lb = base_lb.den.mul_u64(9);
        let rhs_lb = base_lb.num.mul_u64(5);
        if lhs_lb <= rhs_lb {
            return None;
        }
        let lhs_ub = base_ub.den.mul_u64(9);
        let rhs_ub = base_ub.num.mul_u64(5);
        if lhs_ub <= rhs_ub {
            return None;
        }
        let diff_lb = lhs_lb.sub(&rhs_lb);
        let diff_ub = lhs_ub.sub(&rhs_ub);
        let d_lb = BigRat::from_big(diff_lb, rhs_lb).to_approx_f64();
        let d_ub = BigRat::from_big(diff_ub, rhs_ub).to_approx_f64();
        if !d_lb.is_finite() || !d_ub.is_finite() || d_lb <= 0.0 || d_ub <= 0.0 {
            return None;
        }
        Some(Self {
            d_lb_hi: d_lb * (1.0 + 1e-14),
            d_ub_lo: d_ub * (1.0 - 1e-14),
            d_1mod5,
            require_either_5witness_s10,
            require_both_5witness,
            need_any_1mod125,
        })
    }

    #[inline]
    fn p8_can_be_5witness_with_one_larger_prime(
        &self,
        p8: u64,
        s10: &[u128],
        q_lo: u64,
        q_hi_opt: Option<u64>,
        need_q_1mod125: bool,
    ) -> bool {
        let Some(mut r) = phi5_div5_u128(p8 as u128) else {
            return true;
        };
        for &q in s10 {
            while r % q == 0 {
                r /= q;
            }
        }
        if r == 1 {
            return true;
        }
        let p8_u = p8 as u128;
        if r <= p8_u {
            return false;
        }
        let cand_p9_ok = |p9: u128| -> bool {
            if p9 <= p8_u
                || p9 < (q_lo as u128)
                || q_hi_opt.is_some_and(|qh| p9 > qh as u128)
                || p9 % 10 != 1
                || (need_q_1mod125 && p9 % 125 != 1)
            {
                return false;
            }
            if p9 > 43
                && (p9 % 3 == 0
                    || p9 % 7 == 0
                    || p9 % 11 == 0
                    || p9 % 13 == 0
                    || p9 % 17 == 0
                    || p9 % 19 == 0
                    || p9 % 23 == 0
                    || p9 % 29 == 0
                    || p9 % 31 == 0
                    || p9 % 37 == 0
                    || p9 % 41 == 0
                    || p9 % 43 == 0)
            {
                return false;
            }
            if p9 > (u64::MAX as u128)
                && phi5_mod_prime_u128(p9, p8_u) != 0
                && !s10.iter().any(|&q| phi5_mod_prime_u128(p9, q) == 0)
            {
                return false;
            }
            is_probable_prime_u128(p9) && is_phi5_smooth_over_plus_u128(p9, s10, p8)
        };
        if cand_p9_ok(r) {
            return true;
        }
        if (r & 7) == 1 {
            let q2 = iroot_u128(r, 2);
            if q2.checked_mul(q2) == Some(r) && cand_p9_ok(q2) {
                return true;
            }
        }
        let q3 = iroot_u128(r, 3);
        q3.checked_mul(q3).and_then(|v| v.checked_mul(q3)) == Some(r) && cand_p9_ok(q3)
    }

    #[inline]
    fn may_have_partner(&self, p8: u64, table: &PrimeTable) -> bool {
        let pf = p8 as f64;
        let inv_p = 1.0 / pf;
        let num_lo = (self.d_lb_hi - inv_p * (1.0 - 1e-15)) + 4e-16 * self.d_lb_hi;
        let num_hi = (self.d_ub_lo - inv_p * (1.0 + 1e-15)) - 4e-16 * self.d_ub_lo;
        let need_q_1mod125 = self.need_any_1mod125 && p8 % 125 != 1;
        let q_lo_bound = if num_lo.is_finite() && num_lo > 1e-12 {
            let q_lo_f = ((1.0 + inv_p) / num_lo) * (1.0 - 1e-14);
            if q_lo_f.is_finite() && q_lo_f > 0.0 && q_lo_f < (u64::MAX as f64) {
                (q_lo_f.floor().max(0.0) as u64)
                    .saturating_sub(1)
                    .max(p8.saturating_add(2))
            } else {
                p8.saturating_add(2)
            }
        } else {
            p8.saturating_add(2)
        };
        let fallback_ok = |q_lo_arg: u64, q_hi_arg: Option<u64>| -> bool {
            if self.require_both_5witness {
                if !is_prime_u64(p8) {
                    return false;
                }
                if let Some(ref s10) = self.require_either_5witness_s10 {
                    return self.p8_can_be_5witness_with_one_larger_prime(
                        p8,
                        s10,
                        q_lo_arg,
                        q_hi_arg,
                        need_q_1mod125,
                    );
                }
            }
            true
        };
        if !num_lo.is_finite() || !num_hi.is_finite() || num_lo <= 1e-12 || num_hi <= 1e-12 {
            return fallback_ok(q_lo_bound, None);
        }
        let q_lo_f = ((1.0 + inv_p) / num_lo) * (1.0 - 1e-14);
        let q_hi_f = ((1.0 + inv_p) / num_hi) * (1.0 + 1e-14);
        if !q_lo_f.is_finite() || !q_hi_f.is_finite() || q_hi_f > 1e12 {
            return fallback_ok(q_lo_bound, None);
        }
        let q_lo = (q_lo_f.floor().max(0.0) as u64)
            .saturating_sub(1)
            .max(p8.saturating_add(2));
        let q_hi = (q_hi_f.ceil().max(0.0) as u64).saturating_add(1);
        if q_lo > q_hi {
            return false;
        }
        let need_q_1mod5 = self.d_1mod5 >= 2 || (self.d_1mod5 == 1 && p8 % 5 != 1);
        let max_span = if need_q_1mod125 {
            4096
        } else if need_q_1mod5 {
            512
        } else {
            128
        };
        if q_hi - q_lo > max_span {
            return fallback_ok(q_lo, Some(q_hi));
        }
        let pair_ok = |q: u64| -> bool {
            if let Some(ref s10) = self.require_either_5witness_s10 {
                if !is_prime_u64(p8) {
                    return false;
                }
                if self.require_both_5witness {
                    is_phi5_smooth_over_plus(p8, s10, q) && is_phi5_smooth_over_plus(q, s10, p8)
                } else {
                    is_phi5_smooth_over_plus(p8, s10, q) || is_phi5_smooth_over_plus(q, s10, p8)
                }
            } else {
                true
            }
        };
        let last_tbl = *table.primes.last().unwrap_or(&0);
        if q_hi <= last_tbl {
            let mut idx = table.prime_index_ge(q_lo);
            while idx < table.primes.len() {
                let q = table.primes[idx];
                if q > q_hi {
                    break;
                }
                if (!need_q_1mod5 || q % 5 == 1) && (!need_q_1mod125 || q % 125 == 1) && pair_ok(q)
                {
                    return true;
                }
                idx += 1;
            }
            return false;
        }
        if need_q_1mod5 {
            let step = if need_q_1mod125 { 250u64 } else { 10u64 };
            let r = q_lo % step;
            let mut cand = if r <= 1 {
                q_lo.saturating_add(1 - r)
            } else {
                match q_lo.checked_add(step + 1 - r) {
                    Some(v) => v,
                    None => return false,
                }
            };
            while cand <= q_hi {
                if (cand <= 31
                    || (cand % 3 != 0
                        && cand % 7 != 0
                        && cand % 11 != 0
                        && cand % 13 != 0
                        && cand % 17 != 0
                        && cand % 19 != 0
                        && cand % 23 != 0
                        && cand % 29 != 0
                        && cand % 31 != 0))
                    && is_prime_u64(cand)
                    && pair_ok(cand)
                {
                    return true;
                }
                match cand.checked_add(step) {
                    Some(nxt) => cand = nxt,
                    None => break,
                }
            }
            false
        } else {
            let mut cand = q_lo | 1;
            while cand <= q_hi {
                if (cand == 3 || cand == 5 || cand == 7 || (cand % 3 != 0 && cand % 5 != 0 && cand % 7 != 0))
                    && is_prime_u64(cand)
                    && pair_ok(cand)
                {
                    return true;
                }
                match cand.checked_add(2) {
                    Some(nxt) => cand = nxt,
                    None => break,
                }
            }
            false
        }
    }
}

/// When `rem == 2`, `v5_fixed < v5_target`, and `free_1mod5 == 0`, returns `Some((cap9, case_a_w_cands))`
/// covering all completions where exactly one of the two remaining primes is a 5-witness (`w <= max(cap, cap9)`).
fn rem2_two_slot_case_a(
    st: &SearchState,
    eff_cursor: u64,
    cap: u64,
    base_ub: &BigRat,
    table: &PrimeTable,
) -> Option<(u64, Vec<u64>)> {
    let p8_star = table.next_prime_ge_checked(eff_cursor)?;
    let ub_star = base_ub.mul_u64s_raw(p8_star, p8_star - 1);
    if ub_star.cmp_nine_fifths() != Ordering::Less {
        return None;
    }
    let lhs = ub_star.den.mul_u64(9);
    let rhs = ub_star.num.mul_u64(5);
    let diff = lhs.sub(&rhs);
    let (quot, rem_div) = lhs.div_rem(&diff);
    let mut q_min = quot.to_u128()?;
    if !rem_div.is_zero() {
        q_min = q_min.checked_add(1)?;
    }
    let cap9 = u64::try_from(q_min).ok()?;
    let s10: Vec<u128> = st
        .primes
        .keys()
        .copied()
        .filter(|&q| q % 10 == 1)
        .collect();
    let cands = enum_phi5_smooth_candidates(eff_cursor, cap.max(cap9), &s10, 50_000)?;
    Some((cap9, cands))
}

fn solve_phi5_div5_u128_exact(target: u128, lo_10: u64, hi_10: u64) -> Option<u64> {
    if lo_10 > hi_10 {
        return None;
    }
    let t_f64 = (target as f64) * 5.0;
    if t_f64.is_finite() && t_f64 > 0.0 {
        let p_est = t_f64.powf(0.25);
        let lo_b = ((p_est * (1.0 - 1e-12)).floor().max(0.0) as u64)
            .saturating_sub(2)
            .max(lo_10);
        let hi_b = ((p_est * (1.0 + 1e-12)).ceil().max(0.0) as u64)
            .saturating_add(2)
            .min(hi_10);
        if lo_b > hi_b {
            return None;
        }
        let r10 = lo_b % 10;
        let mut cand = if r10 <= 1 {
            lo_b.saturating_add(1 - r10)
        } else {
            match lo_b.checked_add(11 - r10) {
                Some(v) => v,
                None => return None,
            }
        };
        let t_lo64 = (target as u64).wrapping_mul(5);
        while cand <= hi_b {
            let c2 = cand.wrapping_mul(cand);
            let c3 = c2.wrapping_mul(cand);
            let c4 = c2.wrapping_mul(c2);
            let phi_lo64 = 1u64
                .wrapping_add(cand)
                .wrapping_add(c2)
                .wrapping_add(c3)
                .wrapping_add(c4);
            if phi_lo64 == t_lo64 && phi5_div5_u128(cand as u128) == Some(target) {
                return Some(cand);
            }
            match cand.checked_add(10) {
                Some(nxt) => cand = nxt,
                None => break,
            }
        }
        return None;
    }
    let mut lo = lo_10;
    let mut hi = hi_10;
    while lo <= hi {
        let mid = lo + (hi - lo) / 2;
        let Some(val) = phi5_div5_u128(mid as u128) else {
            if mid == 0 {
                break;
            }
            hi = mid - 1;
            continue;
        };
        match val.cmp(&target) {
            Ordering::Equal => return Some(mid),
            Ordering::Less => lo = mid + 1,
            Ordering::Greater => {
                if mid == 0 {
                    break;
                }
                hi = mid - 1;
            }
        }
    }
    None
}

fn solve_phi5_div5_big_exact(target: &BigUint, lo_10: u64, hi_10: u64) -> Option<u64> {
    if lo_10 > hi_10 {
        return None;
    }
    if hi_10 <= (1u64 << 52) {
        let t_f64 = target.to_approx_f64() * 5.0;
        if t_f64.is_finite() && t_f64 > 0.0 {
            let p_est = t_f64.powf(0.25);
            let lo_b = ((p_est * (1.0 - 1e-13)).floor().max(0.0) as u64)
                .saturating_sub(2)
                .max(lo_10);
            let hi_b = ((p_est * (1.0 + 1e-13)).ceil().max(0.0) as u64)
                .saturating_add(2)
                .min(hi_10);
            if lo_b > hi_b {
                return None;
            }
            let r10 = lo_b % 10;
            let mut cand = if r10 <= 1 {
                lo_b.saturating_add(1 - r10)
            } else {
                match lo_b.checked_add(11 - r10) {
                    Some(v) => v,
                    None => return None,
                }
            };
            let t_lo64 = target.low_u64().wrapping_mul(5);
            while cand <= hi_b {
                let c2 = cand.wrapping_mul(cand);
                let c3 = c2.wrapping_mul(cand);
                let c4 = c2.wrapping_mul(c2);
                let phi_lo64 = 1u64
                    .wrapping_add(cand)
                    .wrapping_add(c2)
                    .wrapping_add(c3)
                    .wrapping_add(c4);
                if phi_lo64 == t_lo64 && &phi5_div5_big(cand) == target {
                    return Some(cand);
                }
                match cand.checked_add(10) {
                    Some(nxt) => cand = nxt,
                    None => break,
                }
            }
            return None;
        }
    }
    let mut lo = lo_10;
    let mut hi = hi_10;
    while lo <= hi {
        let mid = lo + (hi - lo) / 2;
        let val = phi5_div5_big(mid);
        match val.cmp(target) {
            Ordering::Equal => return Some(mid),
            Ordering::Less => lo = mid + 1,
            Ordering::Greater => {
                if mid == 0 {
                    break;
                }
                hi = mid - 1;
            }
        }
    }
    None
}

/// Enumerate all primes `p` in `[eff_cursor, cap)` with `p % 10 == 1` whose cyclotomic part
/// `Phi_5(p)/5` factors completely over `s10` (every prime factor of `Phi_5(p)/5` is `1 mod 10`).
/// Returns `None` only if the smooth-lattice search exceeds `budget` steps.
fn enum_phi5_smooth_candidates(
    eff_cursor: u64,
    cap: u64,
    s10: &[u128],
    budget: usize,
) -> Option<Vec<u64>> {
    let prof_t0 = if profile_slow_enabled() {
        Some(Instant::now())
    } else {
        None
    };
    let lo_p = eff_cursor.max(11);
    if cap <= lo_p || s10.is_empty() {
        return Some(Vec::new());
    }
    let rem_lo = lo_p % 10;
    let lo_10 = if rem_lo <= 1 {
        lo_p.saturating_add(1 - rem_lo)
    } else {
        match lo_p.checked_add(11 - rem_lo) {
            Some(v) => v,
            None => return Some(Vec::new()),
        }
    };
    let max_cand = cap - 1;
    if max_cand < lo_10 {
        return Some(Vec::new());
    }
    let rem_hi = max_cand % 10;
    let hi_10 = if rem_hi >= 1 {
        max_cand - (rem_hi - 1)
    } else {
        max_cand.saturating_sub(9)
    };
    if hi_10 < lo_10 {
        return Some(Vec::new());
    }

    let mut primes_desc: Vec<u128> = s10.to_vec();
    primes_desc.sort_unstable_by(|a, b| b.cmp(a));
    primes_desc.dedup();
    let mut out = Vec::new();
    let mut steps = 0usize;

    if let Some(u_u128) = phi5_div5_u128(hi_10 as u128) {
        let l_u128 = phi5_div5_u128(lo_10 as u128).unwrap();
        #[allow(clippy::too_many_arguments)]
        fn rec_u128(
            idx: usize,
            cur: u128,
            primes: &[u128],
            l: u128,
            u: u128,
            lo_10: u64,
            hi_10: u64,
            steps: &mut usize,
            budget: usize,
            out: &mut Vec<u64>,
        ) -> bool {
            let q = primes[idx];
            if idx + 1 == primes.len() {
                let mut pcur = cur;
                while pcur <= u {
                    if *steps >= budget {
                        return false;
                    }
                    *steps += 1;
                    if pcur >= l && (pcur & 3) == 1 {
                        if let Some(p) = solve_phi5_div5_u128_exact(pcur, lo_10, hi_10) {
                            if p % 10 == 1 && is_prime_u64(p) {
                                out.push(p);
                            }
                        }
                    }
                    match pcur.checked_mul(q) {
                        Some(nxt) => pcur = nxt,
                        None => break,
                    }
                }
                return true;
            }
            let mut pcur = cur;
            while pcur <= u {
                if *steps >= budget {
                    return false;
                }
                *steps += 1;
                if !rec_u128(idx + 1, pcur, primes, l, u, lo_10, hi_10, steps, budget, out) {
                    return false;
                }
                match pcur.checked_mul(q) {
                    Some(nxt) => pcur = nxt,
                    None => break,
                }
            }
            true
        }
        if !rec_u128(
            0,
            1,
            &primes_desc,
            l_u128,
            u_u128,
            lo_10,
            hi_10,
            &mut steps,
            budget,
            &mut out,
        ) {
            return None;
        }
    } else {
        let l_big = phi5_div5_big(lo_10);
        let u_big = phi5_div5_big(hi_10);
        let primes_big: Vec<BigUint> = primes_desc.iter().map(|&q| BigUint::from_u128(q)).collect();
        let last_q_u128 = *primes_desc.last().unwrap();
        let last_q_big = primes_big.last().unwrap();
        let mut last_pows = vec![BigUint::one()];
        loop {
            let nxt = if let Ok(qu) = u64::try_from(last_q_u128) {
                last_pows.last().unwrap().mul_u64(qu)
            } else {
                last_pows.last().unwrap().mul(last_q_big)
            };
            if nxt > u_big {
                break;
            }
            last_pows.push(nxt);
        }
        let last_log2 = (last_q_u128 as f64).log2();
        #[allow(clippy::too_many_arguments)]
        fn rec_big(
            idx: usize,
            cur: BigUint,
            primes_u128: &[u128],
            primes_big: &[BigUint],
            last_pows: &[BigUint],
            last_log2: f64,
            l: &BigUint,
            u: &BigUint,
            lo_10: u64,
            hi_10: u64,
            steps: &mut usize,
            budget: usize,
            out: &mut Vec<u64>,
        ) -> bool {
            let q_u128 = primes_u128[idx];
            let q_big = &primes_big[idx];
            let mul_q = |x: &BigUint| -> BigUint {
                if let Ok(qu) = u64::try_from(q_u128) {
                    x.mul_u64(qu)
                } else {
                    x.mul(q_big)
                }
            };
            if idx + 1 == primes_big.len() {
                let mut k = if &cur >= l {
                    0usize
                } else {
                    let dbits = l.bit_len().saturating_sub(cur.bit_len()) as f64;
                    ((dbits / last_log2).floor() as usize).min(last_pows.len() - 1)
                };
                while k > 0 && &cur.mul(&last_pows[k - 1]) >= l {
                    k -= 1;
                }
                while k < last_pows.len() {
                    if *steps >= budget {
                        return false;
                    }
                    *steps += 1;
                    let pcur = cur.mul(&last_pows[k]);
                    if &pcur > u {
                        break;
                    }
                    // For any p == 1 (mod 10), Phi_5(p)/5 == 1 (mod 20), hence 1 (mod 4).
                    if &pcur >= l && (pcur.low_u64() & 3) == 1 {
                        if let Some(p) = solve_phi5_div5_big_exact(&pcur, lo_10, hi_10) {
                            if p % 10 == 1 && is_prime_u64(p) {
                                out.push(p);
                            }
                        }
                    }
                    k += 1;
                }
                return true;
            }
            let mut pcur = cur;
            while &pcur <= u {
                if *steps >= budget {
                    return false;
                }
                *steps += 1;
                if !rec_big(
                    idx + 1,
                    pcur.clone(),
                    primes_u128,
                    primes_big,
                    last_pows,
                    last_log2,
                    l,
                    u,
                    lo_10,
                    hi_10,
                    steps,
                    budget,
                    out,
                ) {
                    return false;
                }
                pcur = mul_q(&pcur);
            }
            true
        }
        if !rec_big(
            0,
            BigUint::one(),
            &primes_desc,
            &primes_big,
            &last_pows,
            last_log2,
            &l_big,
            &u_big,
            lo_10,
            hi_10,
            &mut steps,
            budget,
            &mut out,
        ) {
            if let Some(t0) = prof_t0 {
                let ms = t0.elapsed().as_millis();
                if ms >= 100 {
                    eprintln!(
                        "[slow smooth] {}ms budget_exceeded eff={} cap={} s10={:?}",
                        ms, eff_cursor, cap, s10
                    );
                }
            }
            return None;
        }
    }

    out.sort_unstable();
    if let Some(t0) = prof_t0 {
        let ms = t0.elapsed().as_millis();
        if ms >= 100 {
            eprintln!(
                "[slow smooth] {}ms hits={} eff={} cap={} s10={:?}",
                ms,
                out.len(),
                eff_cursor,
                cap,
                s10
            );
        }
    }
    Some(out)
}

#[inline]
fn sigma_even_mod8(p: u128, exp: u32) -> u8 {
    let half = (exp / 2) as u128;
    let factor = (1u128 + half * ((p % 8) + 1)) % 8;
    factor as u8
}

#[derive(Debug, PartialEq, Eq)]
enum FactorExtract {
    Ok(Vec<u128>),
    Overflow,
    Skipped,
}

fn extract_new_factors_u128(
    val: u128,
    known: &BTreeMap<u128, PrimeState>,
    rem_slots: usize,
    phi5_only: bool,
    skip_huge_probable_prime: bool,
    max_allowed_prime: Option<u128>,
    table: &PrimeTable,
) -> FactorExtract {
    let mut rem = val;
    while rem % 3 == 0 {
        rem /= 3;
    }
    for &q in known.keys() {
        while rem % q == 0 {
            rem /= q;
        }
    }
    if rem == 1 {
        return FactorExtract::Ok(Vec::new());
    }
    if rem_slots == 0 {
        return FactorExtract::Overflow;
    }

    let mut new_primes: Vec<u128> = Vec::with_capacity(rem_slots.min(8));
    let small_primes: &[u64] = if phi5_only {
        &table.primes_1mod10_20k
    } else {
        &table.primes
    };
    for &sp in small_primes {
        if sp > 20_000 {
            break;
        }
        let sp_u = sp as u128;
        if sp_u * sp_u > rem {
            break;
        }
        if sp_u == 3 || known.contains_key(&sp_u) {
            continue;
        }
        if rem % sp_u == 0 {
            if new_primes.len() >= rem_slots {
                return FactorExtract::Overflow;
            }
            new_primes.push(sp_u);
            while rem % sp_u == 0 {
                rem /= sp_u;
            }
            if rem == 1 {
                return FactorExtract::Ok(new_primes);
            }
            if new_primes.len() >= rem_slots {
                return FactorExtract::Overflow;
            }
        }
    }

    let slots_left = rem_slots - new_primes.len();
    if slots_left == 1 {
        if let Some(max_p) = max_allowed_prime {
            if rem >= max_p {
                let mut base = rem;
                while let Some(r) = exact_prime_power_root_above_20k(base) {
                    base = r;
                }
                if base >= max_p {
                    return FactorExtract::Overflow;
                }
            }
        }
    }
    if !is_probable_prime_u128(rem) {
        if slots_left == 1 {
            match exact_prime_power_root_above_20k(rem) {
                None => return FactorExtract::Overflow,
                Some(r) => {
                    let facs = factor_u128(r, table);
                    if facs.len() != 1 {
                        return FactorExtract::Overflow;
                    }
                    let q = facs[0].0;
                    if q != 3 && !known.contains_key(&q) && !new_primes.contains(&q) {
                        new_primes.push(q);
                    }
                    return FactorExtract::Ok(new_primes);
                }
            }
        }
        for (q, _) in factor_u128(rem, table) {
            if q != 3 && !known.contains_key(&q) && !new_primes.contains(&q) {
                if new_primes.len() >= rem_slots {
                    return FactorExtract::Overflow;
                }
                new_primes.push(q);
            }
        }
        return FactorExtract::Ok(new_primes);
    }

    if skip_huge_probable_prime && rem > SORENSON_WEBSTER_LIMIT {
        return FactorExtract::Skipped;
    }
    if is_prime_u128(rem) {
        if !known.contains_key(&rem) && !new_primes.contains(&rem) {
            if new_primes.len() >= rem_slots {
                return FactorExtract::Overflow;
            }
            new_primes.push(rem);
        }
        return FactorExtract::Ok(new_primes);
    }
    for (q, _) in factor_u128(rem, table) {
        if q != 3 && !known.contains_key(&q) && !new_primes.contains(&q) {
            if new_primes.len() >= rem_slots {
                return FactorExtract::Overflow;
            }
            new_primes.push(q);
        }
    }
    FactorExtract::Ok(new_primes)
}

fn apply_fix_prime(
    st: &mut SearchState,
    p: u128,
    exp: u32,
    table: &PrimeTable,
    mag: Option<&MagnitudeBound>,
    stats: &mut CertStats,
) -> bool {
    let v3_contrib = if p == 5 {
        0
    } else {
        vp_sigma_prime_power(3, p, exp, table)
    };
    let v5_contrib = if p == 5 {
        0
    } else {
        vp_sigma_prime_power(5, p, exp, table)
    };

    if let Some(&PrimeState::Free {
        min_e,
        forbid_v5,
        forced_v5,
    }) = st.primes.get(&p)
    {
        if exp < min_e {
            stats.pruned_lower_bound += 1;
            return false;
        }
        if forbid_v5 && v5_contrib > 0 {
            stats.pruned_v5 += 1;
            return false;
        }
        if forced_v5 && v5_contrib == 0 {
            stats.pruned_v5 += 1;
            return false;
        }
    }

    st.primes.insert(p, PrimeState::Fixed(exp));
    st.sigma_mod8_fixed = (st.sigma_mod8_fixed * sigma_even_mod8(p, exp)) % 8;

    if p == 5 {
        st.v5_target = Some(exp - 1);
    } else {
        st.v3_fixed += v3_contrib;
        if st.v3_fixed > 2 {
            stats.pruned_v3 += 1;
            return false;
        }
        st.v5_fixed += v5_contrib;
        if let Some(t5) = st.v5_target {
            if st.v5_fixed > t5 {
                stats.pruned_v5 += 1;
                return false;
            }
        }
    }

    if let Some(m) = mag {
        if exceeds_magnitude_bound(st, m, table) == Some(true) {
            stats.pruned_magnitude += 1;
            return false;
        }
    }

    if st.min_new_1mod5().is_none() {
        stats.pruned_v5 += 1;
        return false;
    }

    if let Some(s_u128) = sigma_prime_power_u128(p, exp) {
        let rem_slots = st.remaining_slots();
        match extract_new_factors_u128(s_u128, &st.primes, rem_slots, false, false, None, table) {
            FactorExtract::Ok(new_qs) => {
                for q in new_qs {
                    if q < (st.cursor as u128) {
                        stats.pruned_forced_overflow += 1;
                        return false;
                    }
                    st.primes.insert(q, PrimeState::free(2));
                }
            }
            FactorExtract::Overflow => {
                stats.pruned_forced_overflow += 1;
                return false;
            }
            FactorExtract::Skipped => unreachable!(),
        }
    } else {
        let mut rem = sigma_prime_power_big(p, exp);
        while rem.div_rem_u64(3).1 == 0 {
            rem = rem.div_rem_u64(3).0;
        }
        let known: Vec<u128> = st.primes.keys().copied().collect();
        for q in known {
            let q_big = BigUint::from_u128(q);
            loop {
                let (quo, r) = rem.div_rem(&q_big);
                if r.is_zero() {
                    rem = quo;
                } else {
                    break;
                }
            }
        }
        if !rem.is_one() {
            for &sp in &table.primes {
                if sp <= 5 || sp > 50_000 {
                    if sp > 50_000 {
                        break;
                    }
                    continue;
                }
                if rem.div_rem_u64(sp).1 == 0 {
                    if sp < st.cursor || st.remaining_slots() == 0 {
                        stats.pruned_forced_overflow += 1;
                        return false;
                    }
                    st.primes.insert(sp as u128, PrimeState::free(2));
                    while rem.div_rem_u64(sp).1 == 0 {
                        rem = rem.div_rem_u64(sp).0;
                    }
                }
            }
            if !rem.is_one() {
                if st.remaining_slots() == 0 {
                    stats.pruned_forced_overflow += 1;
                    return false;
                }
                if let Some(u) = rem.to_u128() {
                    let rem_slots = st.remaining_slots();
                    match extract_new_factors_u128(u, &st.primes, rem_slots, false, false, None, table) {
                        FactorExtract::Ok(new_qs) => {
                            for q in new_qs {
                                st.primes.insert(q, PrimeState::free(2));
                            }
                        }
                        FactorExtract::Overflow => {
                            stats.pruned_forced_overflow += 1;
                            return false;
                        }
                        FactorExtract::Skipped => unreachable!(),
                    }
                } else {
                    stats.uncertified_leaves += 1;
                    return false;
                }
            }
        }
    }

    true
}

type StealCtx<'a, 'b> = Option<(&'a WorkPool<'b>, &'a Arc<UnitControl>, usize)>;

#[inline]
fn is_small_free(p: u128, min_e: u32) -> bool {
    min_e <= 18 && (min_e as f64) * (p as f64).log2() <= 55.0
}

fn spawn_or_run(
    mut child: SearchState,
    table: &PrimeTable,
    mag: Option<&MagnitudeBound>,
    ctx: StealCtx<'_, '_>,
    stats: &mut CertStats,
) {
    if let Some((pool, ctrl, depth)) = ctx {
        if depth <= 40 && pool.try_push_child(child.clone(), depth + 1, ctrl) {
            return;
        }
        dfs_internal(&mut child, table, mag, Some((pool, ctrl, depth + 1)), stats);
    } else {
        dfs_internal(&mut child, table, mag, None, stats);
    }
}

fn dfs_internal(
    st: &mut SearchState,
    table: &PrimeTable,
    mag: Option<&MagnitudeBound>,
    ctx: StealCtx<'_, '_>,
    stats: &mut CertStats,
) {
    stats.nodes_visited += 1;

    if st.remaining_slots() == 0 {
        if st.v3_fixed < 2 {
            let has_free_1mod3 = st
                .primes
                .iter()
                .any(|(&p, &pst)| p % 3 == 1 && matches!(pst, PrimeState::Free { .. }));
            if !has_free_1mod3 {
                stats.pruned_v3 += 1;
                return;
            }
        }

        if st.all_fixed() {
            if st.sigma_mod8_fixed != 5 {
                stats.pruned_mod8 += 1;
                return;
            }
        } else {
            let has_free_1mod4 = st
                .primes
                .iter()
                .any(|(&p, &pst)| p % 4 == 1 && matches!(pst, PrimeState::Free { .. }));
            if !has_free_1mod4 && st.sigma_mod8_fixed % 4 != 1 {
                stats.pruned_mod8 += 1;
                return;
            }
            let has_free_not7mod8 = st
                .primes
                .iter()
                .any(|(&p, &pst)| p % 8 != 7 && matches!(pst, PrimeState::Free { .. }));
            if !has_free_not7mod8 && st.sigma_mod8_fixed != 5 {
                stats.pruned_mod8 += 1;
                return;
            }
        }
    }

    let mut d_1mod5 = match st.min_new_1mod5() {
        Some(d) => d,
        None => {
            stats.pruned_v5 += 1;
            return;
        }
    };
    if let Some(t5) = st.v5_target {
        let free_1mod5 = st
            .primes
            .iter()
            .filter(|(&q, &pst)| {
                q != 5
                    && q % 5 == 1
                    && matches!(pst, PrimeState::Free { forbid_v5: false, .. })
            })
            .count();
        if st.remaining_slots() == 0 && free_1mod5 == 0 && st.v5_fixed != t5 {
            stats.pruned_v5 += 1;
            return;
        }
    }

    if let Some(m) = mag {
        if exceeds_magnitude_bound(st, m, table) == Some(true) {
            stats.pruned_magnitude += 1;
            return;
        }
    }

    let lb_fast = st.fast_lb_f64();
    let lb_ord_fast = fast_cmp_nine_fifths(lb_fast);
    if lb_ord_fast == Some(Ordering::Greater) {
        stats.pruned_lower_bound += 1;
        return;
    }

    let mut exact_lb_cache: Option<BigRat> = None;
    fn get_or_init_lb<'a>(st: &SearchState, cache: &'a mut Option<BigRat>) -> &'a BigRat {
        if cache.is_none() {
            *cache = Some(st.lower_bound());
        }
        cache.as_ref().unwrap()
    }

    if lb_ord_fast.is_none() || st.all_fixed() {
        let lb = get_or_init_lb(st, &mut exact_lb_cache);
        match lb.cmp_nine_fifths() {
            Ordering::Greater => {
                stats.pruned_lower_bound += 1;
                return;
            }
            Ordering::Equal => {
                if st.all_fixed() {
                    if st.v3_fixed == 2
                        && Some(st.v5_fixed) == st.v5_target
                        && st.sigma_mod8_fixed == 5
                    {
                        stats.solutions_found += 1;
                        println!("FOUND FRIEND OF 10: {:?}", st.primes);
                    } else {
                        stats.pruned_lower_bound += 1;
                    }
                } else if st.remaining_slots() > 0 {
                    stats.pruned_lower_bound += 1;
                } else {
                    let free_pairs: Vec<(u128, u32)> = st
                        .primes
                        .iter()
                        .filter_map(|(&p, &pst)| match pst {
                            PrimeState::Free { min_e, .. } => Some((p, min_e)),
                            PrimeState::Fixed(_) => None,
                        })
                        .collect();
                    let mut fixed_st = st.clone();
                    let mut all_ok = true;
                    for (p, min_e) in free_pairs {
                        if !apply_fix_prime(&mut fixed_st, p, min_e, table, mag, stats) {
                            all_ok = false;
                            break;
                        }
                    }
                    if all_ok
                        && fixed_st.all_fixed()
                        && fixed_st.v3_fixed == 2
                        && Some(fixed_st.v5_fixed) == fixed_st.v5_target
                        && fixed_st.sigma_mod8_fixed == 5
                    {
                        stats.solutions_found += 1;
                        println!("FOUND FRIEND OF 10: {:?}", fixed_st.primes);
                    } else if all_ok {
                        stats.pruned_lower_bound += 1;
                    }
                }
                return;
            }
            Ordering::Less => {}
        }
    }

    if !st.all_fixed() {
        let Some(ub_f64) = st.fast_ub_f64(d_1mod5, table) else {
            stats.uncertified_leaves += 1;
            return;
        };
        let ub_fast = fast_cmp_nine_fifths(ub_f64);
        if ub_fast == Some(Ordering::Less) {
            stats.pruned_upper_bound += 1;
            return;
        }
        if ub_fast.is_none() {
            let Some(ub) = st.upper_bound(d_1mod5, table) else {
                stats.uncertified_leaves += 1;
                return;
            };
            if ub.cmp_nine_fifths() != Ordering::Greater {
                stats.pruned_upper_bound += 1;
                return;
            }
        }
    } else {
        // st.all_fixed() was already checked via exact lb above
        stats.pruned_upper_bound += 1;
        return;
    }

    if st.remaining_slots() == 0 {
        solve_all_primes_chosen(st, table, mag, ctx, stats);
        return;
    }

    let rem = st.remaining_slots();
    let has_free = st
        .primes
        .values()
        .any(|pst| matches!(pst, PrimeState::Free { .. }));

    if rem == 1 && !has_free {
        let lb = get_or_init_lb(st, &mut exact_lb_cache);
        solve_last_prime_exact(st, lb, table, stats);
        return;
    }

    let base_ub_f64 = st.fast_base_ub_f64();
    let mut exact_base_ub_cache: Option<BigRat> = None;
    fn get_or_init_base_ub<'a>(st: &SearchState, cache: &'a mut Option<BigRat>) -> &'a BigRat {
        if cache.is_none() {
            *cache = Some(compute_base_ub(st));
        }
        cache.as_ref().unwrap()
    }
    let base_ub_ord_fast = fast_cmp_nine_fifths(base_ub_f64);
    let base_ub_lt = match base_ub_ord_fast {
        Some(Ordering::Less) => true,
        Some(_) => false,
        None => get_or_init_base_ub(st, &mut exact_base_ub_cache).cmp_nine_fifths() == Ordering::Less,
    };

    let mut eff_cursor = st.cursor;
    let mut p_min_lb: u64 = 0;
    if base_ub_lt {
        let may_bump = if !lb_fast.is_finite() || lb_fast >= 1.8 - FAST_CMP_BAND {
            true
        } else {
            let p_min_est = (5.0 * lb_fast) / (9.0 - 5.0 * lb_fast);
            p_min_est * 1.001 + 100.0 >= (eff_cursor as f64)
        };
        if may_bump {
            let lb = get_or_init_lb(st, &mut exact_lb_cache);
            let u_num = lb.den.mul_u64(9);
            let u_den = lb.num.mul_u64(5);
            if u_num > u_den {
                let diff = u_num.sub(&u_den);
                let (q_min, _) = u_den.div_rem(&diff);
                if let Some(q_u128) = q_min.to_u128() {
                    let p_min = u64::try_from(q_u128).unwrap_or(u64::MAX).saturating_add(1);
                    p_min_lb = p_min;
                    if p_min > eff_cursor {
                        eff_cursor = p_min;
                    }
                }
            }
        }
        if prime_cap_within_fast(
            st,
            base_ub_f64,
            &mut exact_base_ub_cache,
            d_1mod5,
            eff_cursor,
            eff_cursor,
            table,
        ) {
            stats.pruned_prime_cap += 1;
            return;
        }
    }

    // Unconditional forbid_v5 propagation across all rem >= 1 using cached small Phi_5(w)/5 factors
    if st.v5_target.is_some() {
        let v5_cands: Vec<(u128, u32, bool)> = st
            .primes
            .iter()
            .filter_map(|(&w, &pst)| {
                if w != 5 && w % 5 == 1 {
                    if let PrimeState::Free {
                        min_e,
                        forbid_v5: false,
                        forced_v5,
                    } = pst
                    {
                        return Some((w, min_e, forced_v5));
                    }
                }
                None
            })
            .collect();
        if !v5_cands.is_empty()
            && (p_min_lb > 11
                || !lb_fast.is_finite()
                || lb_fast >= 1.8 - FAST_CMP_BAND
                || (5.0 * lb_fast) / (9.0 - 5.0 * lb_fast) > 10.0)
        {
            let p_min_est_hi: u64 = if p_min_lb > 0 {
                p_min_lb
            } else if !lb_fast.is_finite() || lb_fast >= 1.8 - FAST_CMP_BAND {
                u64::MAX
            } else {
                (((5.0 * lb_fast) / (9.0 - 5.0 * lb_fast)) * 1.01 + 10.0) as u64
            };
            let mut changed_v5 = false;
            for (w, min_e, forced_v5) in v5_cands {
                let small_facs = phi5_small_factors_20k(w, table);
                if small_facs
                    .iter()
                    .any(|&q| q < p_min_est_hi && !st.primes.contains_key(&(q as u128)))
                {
                    if p_min_lb == 0 {
                        let lb = get_or_init_lb(st, &mut exact_lb_cache);
                        let u_num = lb.den.mul_u64(9);
                        let u_den = lb.num.mul_u64(5);
                        if u_num > u_den {
                            let diff = u_num.sub(&u_den);
                            let (q_min, _) = u_den.div_rem(&diff);
                            if let Some(q_u128) = q_min.to_u128() {
                                p_min_lb =
                                    u64::try_from(q_u128).unwrap_or(u64::MAX).saturating_add(1);
                            }
                        }
                    }
                    if p_min_lb > 0
                        && small_facs
                            .iter()
                            .any(|&q| q < p_min_lb && !st.primes.contains_key(&(q as u128)))
                    {
                        if forced_v5 {
                            stats.pruned_v5 += 1;
                            return;
                        }
                        st.primes.insert(
                            w,
                            PrimeState::Free {
                                min_e,
                                forbid_v5: true,
                                forced_v5: false,
                            },
                        );
                        changed_v5 = true;
                        continue;
                    }
                }
                if p_min_lb > 20_000 && rem <= 2 && base_ub_lt && w <= 500_000 {
                    if let Some(phi5_val) = phi5_div5_u128(w) {
                        let invalid_v5 = match extract_new_factors_u128(
                            phi5_val, &st.primes, rem, true, true, None, table,
                        ) {
                            FactorExtract::Overflow => true,
                            FactorExtract::Ok(new_facs) => {
                                new_facs.iter().any(|&r| r < (p_min_lb as u128))
                            }
                            FactorExtract::Skipped => false,
                        };
                        if invalid_v5 {
                            if forced_v5 {
                                stats.pruned_v5 += 1;
                                return;
                            }
                            st.primes.insert(
                                w,
                                PrimeState::Free {
                                    min_e,
                                    forbid_v5: true,
                                    forced_v5: false,
                                },
                            );
                            changed_v5 = true;
                        }
                    }
                }
            }
            if changed_v5 {
                d_1mod5 = match st.min_new_1mod5() {
                    Some(d) => d,
                    None => {
                        stats.pruned_v5 += 1;
                        return;
                    }
                };
                if base_ub_lt
                    && prime_cap_within_fast(
                        st,
                        base_ub_f64,
                        &mut exact_base_ub_cache,
                        d_1mod5,
                        eff_cursor,
                        eff_cursor,
                        table,
                    )
                {
                    stats.pruned_prime_cap += 1;
                    return;
                }
            }
        }
    }

    // Lazy rem == 1 prime cap cache (evaluated only when needed so early splits skip BigRat cost)
    let mut cap_opt_rem1_cache: Option<Option<u64>> = None;

    // Zsigmondy forced-5-witness check at rem == 1 (using exact mod 5 / 25 / 125 bounds)
    let mut unknown_must_be_5witness = false;
    if rem == 1 {
        if let Some(t5) = st.v5_target {
            let c5_cur = st.count_1mod5_total();
            let c25_cur = st.count_1mod25_total();
            let c125_cur = st.count_1mod125_total();
            let existing_cap_rem1: usize = st
                .primes
                .iter()
                .filter(|(&q, &pst)| {
                    q != 5 && q % 5 == 1 && matches!(pst, PrimeState::Free { forbid_v5: false, .. })
                })
                .map(|(&q, _)| {
                    c5_cur
                        .min(2 + c25_cur - usize::from(q % 25 == 1))
                        .min(3 + c125_cur - usize::from(q % 125 == 1))
                })
                .sum();
            if (st.v5_fixed as usize) + existing_cap_rem1 < (t5 as usize) {
                unknown_must_be_5witness = true;
            }
        }
    }

    // 5-witness Phi_5(w)/5 forcing when rem == 1 and v5_fixed == 0
    if !unknown_must_be_5witness && rem == 1 && st.v5_fixed == 0 && st.v5_target.unwrap_or(0) >= 1 {
        let any_forced_v5 = st.primes.iter().any(|(&w, &pst)| {
            w != 5 && w % 5 == 1 && matches!(pst, PrimeState::Free { forced_v5: true, .. })
        });
        if !any_forced_v5 {
            let eligible_w = st
                .primes
                .iter()
                .find(|(&w, &pst)| {
                    w != 5
                        && w % 5 == 1
                        && matches!(
                            pst,
                            PrimeState::Free {
                                forbid_v5: false,
                                forced_v5: false,
                                ..
                            }
                        )
                })
                .map(|(&w, &pst)| (w, pst));

            if let Some((w, pst_w)) = eligible_w {
                let cap_opt_rem1 = *cap_opt_rem1_cache.get_or_insert_with(|| {
                    if rem == 1 && base_ub_lt {
                        find_prime_cap_fast(
                            st,
                            base_ub_f64,
                            &mut exact_base_ub_cache,
                            d_1mod5,
                            eff_cursor,
                            table,
                        )
                    } else {
                        None
                    }
                });
                let tiny_scan = w > 50_000
                    && cap_opt_rem1.is_some_and(|c| c.saturating_sub(eff_cursor) <= 500);
                if !tiny_scan {
                    if let PrimeState::Free { min_e, .. } = pst_w {
                        if let Some(phi5_val) = phi5_div5_u128(w) {
                            match extract_new_factors_u128(
                                phi5_val,
                                &st.primes,
                                rem,
                                true,
                                true,
                                cap_opt_rem1.map(|c| c as u128),
                                table,
                            ) {
                                FactorExtract::Skipped => {}
                                FactorExtract::Overflow => {
                                    stats.pruned_forced_overflow += 1;
                                    let mut c_b = st.clone();
                                    c_b.primes.insert(
                                        w,
                                        PrimeState::Free {
                                            min_e,
                                            forbid_v5: true,
                                            forced_v5: false,
                                        },
                                    );
                                    dfs_internal(&mut c_b, table, mag, ctx, stats);
                                    return;
                                }
                                FactorExtract::Ok(new_qs) => {
                                    let mut c_b = st.clone();
                                    c_b.primes.insert(
                                        w,
                                        PrimeState::Free {
                                            min_e,
                                            forbid_v5: true,
                                            forced_v5: false,
                                        },
                                    );
                                    if new_qs.iter().any(|&q| q < (eff_cursor as u128)) {
                                        stats.pruned_lower_bound += 1;
                                        dfs_internal(&mut c_b, table, mag, ctx, stats);
                                        return;
                                    }
                                    let mut c_a = st.clone();
                                    c_a.primes.insert(
                                        w,
                                        PrimeState::Free {
                                            min_e: min_e.max(4),
                                            forbid_v5: false,
                                            forced_v5: true,
                                        },
                                    );
                                    for q in new_qs {
                                        c_a.primes.insert(q, PrimeState::free(2));
                                    }
                                    spawn_or_run(c_b, table, mag, ctx, stats);
                                    dfs_internal(&mut c_a, table, mag, ctx, stats);
                                    return;
                                }
                            }
                        }
                    }
                }
            } else {
                unknown_must_be_5witness = true;
            }
        }
    }

    // Zero-branching 3-witness filter when rem == 1, v3_fixed < 2, and no Free 1-mod-3 prime exists
    let unknown_must_be_3witness = rem == 1
        && st.v3_fixed < 2
        && !st
            .primes
            .iter()
            .any(|(&w, &pst)| w % 3 == 1 && matches!(pst, PrimeState::Free { .. }));

    let cap_thresh = match rem {
        1 => eff_cursor.saturating_add(1_500),
        2 => eff_cursor.saturating_add(400),
        3 => eff_cursor.saturating_add(60),
        _ => eff_cursor.saturating_add(25),
    };
    let min_split_bits: f64 = st
        .primes
        .iter()
        .filter_map(|(&p, &pst)| match pst {
            PrimeState::Free { min_e, .. } => Some(((min_e + 1) as f64) * (p as f64).log2()),
            PrimeState::Fixed(_) => None,
        })
        .fold(f64::INFINITY, f64::min);
    let max_min_e = st
        .primes
        .values()
        .filter_map(|pst| match pst {
            PrimeState::Free { min_e, .. } => Some(*min_e),
            PrimeState::Fixed(_) => None,
        })
        .max()
        .unwrap_or(0);
    let has_small_free = st
        .primes
        .iter()
        .any(|(&p, &pst)| matches!(pst, PrimeState::Free { min_e, .. } if is_small_free(p, min_e)));
    let mut split_any_free = false;
    let base_ub_ord = match base_ub_ord_fast {
        Some(o) => o,
        None => get_or_init_base_ub(st, &mut exact_base_ub_cache).cmp_nine_fifths(),
    };
    let need_free_split = match base_ub_ord {
        Ordering::Greater => {
            split_any_free = true;
            has_free
        }
        Ordering::Equal => {
            if !has_free {
                stats.pruned_lower_bound += 1;
                return;
            }
            if max_min_e >= 24 {
                stats.uncertified_leaves += 1;
                return;
            }
            split_any_free = true;
            true
        }
        Ordering::Less => {
            !unknown_must_be_5witness
                && has_small_free
                && !prime_cap_within_fast(
                    st,
                    base_ub_f64,
                    &mut exact_base_ub_cache,
                    d_1mod5,
                    eff_cursor,
                    cap_thresh,
                    table,
                )
        }
    };

    if need_free_split {
        split_a_free_prime(st, split_any_free, table, mag, ctx, stats);
        return;
    }

    let Some(cap) = (match cap_opt_rem1_cache {
        Some(c) => c,
        None => find_prime_cap_fast(
            st,
            base_ub_f64,
            &mut exact_base_ub_cache,
            d_1mod5,
            eff_cursor,
            table,
        ),
    }) else {
        if has_free && min_split_bits <= 80.0 {
            split_a_free_prime(st, true, table, mag, ctx, stats);
        } else {
            stats.uncertified_leaves += 1;
        }
        return;
    };

    let cap_span = cap.saturating_sub(eff_cursor);
    let smooth_cands =
        if unknown_must_be_5witness && (cap_span > 500 || st.primes.keys().all(|&q| q % 10 != 1)) {
            let s10: Vec<u128> = st
                .primes
                .keys()
                .copied()
                .filter(|&q| q % 10 == 1)
                .collect();
            let res = enum_phi5_smooth_candidates(eff_cursor, cap, &s10, 50_000);
            if let Some(ref cands) = res {
                if cands.is_empty() {
                    stats.pruned_v5 += 1;
                    return;
                }
            }
            res
        } else {
            None
        };

    if smooth_cands.is_none()
        && has_free
        && ((rem == 1
            && ((has_small_free && cap_span > 5_000)
                || (min_split_bits <= 76.0 && cap_span > 50_000)))
            || (rem == 2 && min_split_bits <= 72.0 && cap_span > 1_000_000))
    {
        split_a_free_prime(st, !(rem == 1 && has_small_free), table, mag, ctx, stats);
        return;
    }

    if rem == 2 && base_ub_lt && cap_span > 500 && st.v5_target.is_some_and(|t5| st.v5_fixed < t5) {
        let elig: Vec<(u128, u32)> = st
            .primes
            .iter()
            .filter_map(|(&w, &pst)| {
                if w != 5 && w % 5 == 1 {
                    if let PrimeState::Free {
                        min_e,
                        forbid_v5: false,
                        forced_v5: false,
                    } = pst
                    {
                        return Some((w, min_e));
                    }
                }
                None
            })
            .collect();
        if elig.len() == 1 {
            let (w, min_e) = elig[0];
            if let Some(phi5_val) = phi5_div5_u128(w) {
                match extract_new_factors_u128(
                    phi5_val, &st.primes, rem, true, true, None, table,
                ) {
                    FactorExtract::Skipped => {}
                    FactorExtract::Overflow => {
                        stats.pruned_forced_overflow += 1;
                        let mut c_b = st.clone();
                        c_b.primes.insert(
                            w,
                            PrimeState::Free {
                                min_e,
                                forbid_v5: true,
                                forced_v5: false,
                            },
                        );
                        dfs_internal(&mut c_b, table, mag, ctx, stats);
                        return;
                    }
                    FactorExtract::Ok(new_qs) => {
                        let mut c_b = st.clone();
                        c_b.primes.insert(
                            w,
                            PrimeState::Free {
                                min_e,
                                forbid_v5: true,
                                forced_v5: false,
                            },
                        );
                        if new_qs.iter().any(|&q| q < (eff_cursor as u128)) {
                            stats.pruned_lower_bound += 1;
                            dfs_internal(&mut c_b, table, mag, ctx, stats);
                            return;
                        }
                        let mut c_a = st.clone();
                        c_a.primes.insert(
                            w,
                            PrimeState::Free {
                                min_e: min_e.max(4),
                                forbid_v5: false,
                                forced_v5: true,
                            },
                        );
                        for q in new_qs {
                            c_a.primes.insert(q, PrimeState::free(2));
                        }
                        spawn_or_run(c_b, table, mag, ctx, stats);
                        dfs_internal(&mut c_a, table, mag, ctx, stats);
                        return;
                    }
                }
            }
        }
    }

    let free_1mod5_zero = st.primes.iter().all(|(&q, &pst)| {
        q == 5 || q % 5 != 1 || !matches!(pst, PrimeState::Free { forbid_v5: false, .. })
    });
    let mut rem2_both_1mod5 = false;
    let mut scan_start = eff_cursor;
    if rem == 2
        && base_ub_lt
        && cap_span > 500
        && st.v5_target.is_some_and(|t5| st.v5_fixed < t5)
        && free_1mod5_zero
    {
        if d_1mod5 >= 2 {
            // Both remaining unknown primes are already forced to be 1 mod 10, so Case A is impossible.
            rem2_both_1mod5 = true;
        } else {
            let base_ub_ref = get_or_init_base_ub(st, &mut exact_base_ub_cache);
            let lhs = base_ub_ref.den.mul_u64(9);
            let rhs = base_ub_ref.num.mul_u64(5);
            let diff = lhs.sub(&rhs);
            let (quot, _) = lhs.div_rem(&diff);
            let p8_inf_end = quot
                .to_u128()
                .and_then(|v| u64::try_from(v).ok())
                .map(|v| v.saturating_add(1))
                .unwrap_or(eff_cursor);
            let margin = (eff_cursor / 2_000).clamp(100, 4_000);
            let eff_case_a = eff_cursor.max(p8_inf_end.saturating_add(margin));
            let case_a_start = if eff_case_a < cap && eff_case_a.saturating_sub(eff_cursor) <= 8_000
            {
                eff_case_a
            } else {
                eff_cursor
            };
            if let Some((_cap9, case_a_cands)) =
                rem2_two_slot_case_a(st, case_a_start, cap, base_ub_ref, table)
            {
                for w in case_a_cands {
                    if !st.primes.contains_key(&(w as u128)) {
                        let mut child = st.clone();
                        child.primes.insert(
                            w as u128,
                            PrimeState::Free {
                                min_e: 4,
                                forbid_v5: false,
                                forced_v5: true,
                            },
                        );
                        child.cursor = case_a_start;
                        spawn_or_run(child, table, mag, ctx, stats);
                    }
                }
                rem2_both_1mod5 = true;
                scan_start = case_a_start;
            }
        }
    }
    let max_single_5 = (st.count_1mod5_total() + 1)
        .min(st.count_1mod25_total() + 2)
        .min(st.count_1mod125_total() + 3);
    let require_both_5witness = rem2_both_1mod5
        && st.v5_target
            .is_some_and(|t5| (st.v5_fixed as usize) + max_single_5 < (t5 as usize));
    let need_any_1mod125 = require_both_5witness
        && st.count_1mod125_total() == 0
        && st.v5_target
            .is_some_and(|t5| (st.v5_fixed as usize) + 4 < (t5 as usize));

    let rem2_filter = if rem == 2 && base_ub_lt && cap_span > 500 {
        let lb = get_or_init_lb(st, &mut exact_lb_cache);
        let base_ub = get_or_init_base_ub(st, &mut exact_base_ub_cache);
        let (filter_d, s10_opt) = if rem2_both_1mod5 {
            let s10: Vec<u128> = st
                .primes
                .keys()
                .copied()
                .filter(|&q| q % 10 == 1)
                .collect();
            (d_1mod5.max(2), Some(s10))
        } else {
            (d_1mod5, None)
        };
        Rem2WindowFilter::new(
            lb,
            base_ub,
            filter_d,
            s10_opt,
            require_both_5witness,
            need_any_1mod125,
        )
    } else {
        None
    };

    let visit_prime = |next_p: u64, st_stats: &mut CertStats| {
        if st.primes.contains_key(&(next_p as u128)) {
            return;
        }
        if unknown_must_be_5witness {
            if next_p % 5 != 1 {
                return;
            }
            if let Some(mut rem_phi) = phi5_div5_u128(next_p as u128) {
                while rem_phi % 3 == 0 {
                    rem_phi /= 3;
                }
                for &q in st.primes.keys() {
                    while rem_phi % q == 0 {
                        rem_phi /= q;
                    }
                }
                if rem_phi != 1 {
                    return;
                }
            } else {
                let next_u128 = next_p as u128;
                let divs: Vec<u128> = st
                    .primes
                    .keys()
                    .copied()
                    .filter(|&q| q % 10 == 1 && phi5_mod_prime_u128(next_u128, q) == 0)
                    .collect();
                if divs.is_empty() {
                    return;
                }
                let mut big_rem = phi5_div5_big(next_p);
                for q in divs {
                    if let Ok(qu) = u64::try_from(q) {
                        loop {
                            let (quo, r) = big_rem.div_rem_u64(qu);
                            if r == 0 {
                                big_rem = quo;
                            } else {
                                break;
                            }
                        }
                    } else {
                        let qb = BigUint::from_u128(q);
                        loop {
                            let (quo, r) = big_rem.div_rem(&qb);
                            if r.is_zero() {
                                big_rem = quo;
                            } else {
                                break;
                            }
                        }
                    }
                }
                if !big_rem.is_one() {
                    return;
                }
            }
        }
        if unknown_must_be_3witness {
            if next_p % 3 != 1 {
                return;
            }
            if let Some(mut rem_phi) = phi3_div3_u128(next_p as u128) {
                for &q in st.primes.keys() {
                    while rem_phi % q == 0 {
                        rem_phi /= q;
                    }
                }
                if rem_phi != 1 {
                    return;
                }
            }
        }
        let mut child = st.clone();
        child.primes.insert(
            next_p as u128,
            PrimeState::Free {
                min_e: if unknown_must_be_5witness { 4 } else { 2 },
                forbid_v5: false,
                forced_v5: unknown_must_be_5witness,
            },
        );
        child.cursor = next_p.saturating_add(2);
        if rem >= 2 {
            spawn_or_run(child, table, mag, ctx, st_stats);
        } else {
            dfs_internal(&mut child, table, mag, None, st_stats);
        }
    };

    let scan_t0 = if profile_slow_enabled() {
        if cap_span >= 5_000_000 {
            eprintln!(
                "[big scan start] rem={} eff={} cap={} w5={} w3={} primes={:?}",
                rem, eff_cursor, cap, unknown_must_be_5witness, unknown_must_be_3witness, st.primes
            );
        }
        Some(Instant::now())
    } else {
        None
    };
    let must_be_1mod5 = unknown_must_be_5witness || (d_1mod5 == rem) || rem2_both_1mod5;
    let last_tbl = *table.primes.last().unwrap_or(&0);
    if scan_start > eff_cursor && smooth_cands.is_none() {
        let mut c = eff_cursor;
        if c <= last_tbl {
            let i0 = table.prime_index_ge(c);
            for &next_p in &table.primes[i0..] {
                if next_p >= scan_start {
                    break;
                }
                c = next_p.saturating_add(2);
                visit_prime(next_p, stats);
            }
            if scan_start > last_tbl {
                c = c.max(last_tbl.saturating_add(2)) | 1;
            } else {
                c = scan_start;
            }
        } else {
            c |= 1;
        }
        while c < scan_start {
            if c <= 13 || (c % 3 != 0 && c % 5 != 0 && c % 7 != 0 && c % 11 != 0 && c % 13 != 0) {
                if is_prime_u64(c) {
                    visit_prime(c, stats);
                }
            }
            match c.checked_add(2) {
                Some(nxt) => c = nxt,
                None => break,
            }
        }
    }
    if let Some(cands) = smooth_cands {
        for next_p in cands {
            visit_prime(next_p, stats);
        }
    } else if cap <= last_tbl {
        let i0 = table.prime_index_ge(scan_start);
        for &next_p in &table.primes[i0..] {
            if next_p >= cap {
                break;
            }
            if must_be_1mod5 && next_p % 5 != 1 {
                continue;
            }
            if let Some(ref f) = rem2_filter {
                if !f.may_have_partner(next_p, table) {
                    stats.pruned_prime_cap += 1;
                    continue;
                }
            }
            visit_prime(next_p, stats);
        }
    } else {
        let mut cand = scan_start;
        if cand <= last_tbl {
            let i0 = table.prime_index_ge(cand);
            for &next_p in &table.primes[i0..] {
                cand = next_p.saturating_add(2);
                if must_be_1mod5 && next_p % 5 != 1 {
                    continue;
                }
                if let Some(ref f) = rem2_filter {
                    if !f.may_have_partner(next_p, table) {
                        stats.pruned_prime_cap += 1;
                        continue;
                    }
                }
                visit_prime(next_p, stats);
            }
        }
        if must_be_1mod5 {
            let r10 = cand % 10;
            cand = if r10 <= 1 {
                cand.saturating_add(1 - r10)
            } else {
                cand.saturating_add(11 - r10)
            };
            while cand < cap {
                if cand <= 31
                    || (cand % 3 != 0
                        && cand % 7 != 0
                        && cand % 11 != 0
                        && cand % 13 != 0
                        && cand % 17 != 0
                        && cand % 19 != 0
                        && cand % 23 != 0
                        && cand % 29 != 0
                        && cand % 31 != 0)
                {
                    if let Some(ref f) = rem2_filter {
                        if !f.may_have_partner(cand, table) {
                            stats.pruned_prime_cap += 1;
                            match cand.checked_add(10) {
                                Some(nxt) => cand = nxt,
                                None => break,
                            }
                            continue;
                        }
                    }
                    if is_prime_u64(cand) {
                        visit_prime(cand, stats);
                    }
                }
                match cand.checked_add(10) {
                    Some(nxt) => cand = nxt,
                    None => break,
                }
            }
        } else if let Some(ref f) = rem2_filter {
            let mut c = cand | 1;
            while c < cap {
                if c <= 13
                    || (c % 3 != 0 && c % 5 != 0 && c % 7 != 0 && c % 11 != 0 && c % 13 != 0)
                {
                    if !f.may_have_partner(c, table) {
                        stats.pruned_prime_cap += 1;
                    } else if is_prime_u64(c) {
                        visit_prime(c, stats);
                    }
                }
                match c.checked_add(2) {
                    Some(nxt) => c = nxt,
                    None => break,
                }
            }
        } else {
            while cand < cap {
                let Some(next_p) = table.next_prime_ge_checked(cand) else {
                    break;
                };
                if next_p >= cap {
                    break;
                }
                visit_prime(next_p, stats);
                match next_p.checked_add(2) {
                    Some(nxt) => cand = nxt,
                    None => break,
                }
            }
        }
    }
    if let Some(t0) = scan_t0 {
        let ms = t0.elapsed().as_millis();
        if ms >= 100 {
            eprintln!(
                "[slow scan] {}ms rem={} eff={} cap={} w5={} w3={} primes={:?}",
                ms, rem, eff_cursor, cap, unknown_must_be_5witness, unknown_must_be_3witness, st.primes
            );
        }
    }
    stats.pruned_prime_cap += 1;
}

fn split_a_free_prime(
    st: &SearchState,
    split_any_free: bool,
    table: &PrimeTable,
    mag: Option<&MagnitudeBound>,
    ctx: StealCtx<'_, '_>,
    stats: &mut CertStats,
) {
    let (&p_split, &pst_split) = st
        .primes
        .iter()
        .filter(|(&p, pst)| {
            if split_any_free {
                matches!(pst, PrimeState::Free { .. })
            } else {
                matches!(pst, PrimeState::Free { min_e, .. } if is_small_free(p, *min_e))
            }
        })
        .min_by(|(&p1, &pst1), (&p2, &pst2)| {
            let key = |p: u128, pst: PrimeState| -> f64 {
                match pst {
                    PrimeState::Free { min_e, .. } => ((min_e + 1) as f64) * (p as f64).log2(),
                    PrimeState::Fixed(_) => f64::INFINITY,
                }
            };
            key(p1, pst1).total_cmp(&key(p2, pst2)).then_with(|| p1.cmp(&p2))
        })
        .unwrap();
    let (min_e, forbid_v5, forced_v5) = match pst_split {
        PrimeState::Free {
            min_e,
            forbid_v5,
            forced_v5,
        } => (min_e, forbid_v5, forced_v5),
        PrimeState::Fixed(_) => unreachable!(),
    };

    let mut c2 = st.clone();
    c2.primes.insert(
        p_split,
        PrimeState::Free {
            min_e: min_e + 2,
            forbid_v5,
            forced_v5,
        },
    );
    let mut c1 = st.clone();
    if apply_fix_prime(&mut c1, p_split, min_e, table, mag, stats) {
        spawn_or_run(c2, table, mag, ctx, stats);
        dfs_internal(&mut c1, table, mag, ctx, stats);
    } else {
        dfs_internal(&mut c2, table, mag, ctx, stats);
    }
}

#[inline]
fn fast_prime_cap_within_f64(
    st: &SearchState,
    base_ub_f64: f64,
    d_1mod5: usize,
    eff_cursor: u64,
    limit: u64,
    table: &PrimeTable,
) -> Option<bool> {
    if !base_ub_f64.is_finite() {
        return None;
    }
    let start = eff_cursor.max(limit);
    let primes = st.smallest_unused_primes_typed(d_1mod5, start, table)?;
    let mut prod = base_ub_f64;
    for q in primes {
        prod *= (q as f64) / ((q - 1) as f64);
    }
    match fast_cmp_nine_fifths(prod) {
        Some(Ordering::Less) => Some(true),
        Some(Ordering::Greater) => Some(false),
        Some(Ordering::Equal) | None => None,
    }
}

fn prime_cap_within_fast(
    st: &SearchState,
    base_ub_f64: f64,
    base_ub_cache: &mut Option<BigRat>,
    d_1mod5: usize,
    eff_cursor: u64,
    limit: u64,
    table: &PrimeTable,
) -> bool {
    if let Some(res) = fast_prime_cap_within_f64(st, base_ub_f64, d_1mod5, eff_cursor, limit, table)
    {
        return res;
    }
    if base_ub_cache.is_none() {
        *base_ub_cache = Some(compute_base_ub(st));
    }
    prime_cap_within(
        st,
        base_ub_cache.as_ref().unwrap(),
        d_1mod5,
        eff_cursor,
        limit,
        table,
    )
}

fn prime_cap_within(
    st: &SearchState,
    base_ub: &BigRat,
    d_1mod5: usize,
    eff_cursor: u64,
    limit: u64,
    table: &PrimeTable,
) -> bool {
    let start = eff_cursor.max(limit);
    let Some(primes) = st.smallest_unused_primes_typed(d_1mod5, start, table) else {
        return false;
    };
    let mut r = base_ub.clone();
    for q in primes {
        r = r.mul_u64s_raw(q, q - 1);
    }
    r.cmp_nine_fifths() != Ordering::Greater
}

fn find_prime_cap_fast(
    st: &SearchState,
    base_ub_f64: f64,
    base_ub_cache: &mut Option<BigRat>,
    d_1mod5: usize,
    cursor: u64,
    table: &PrimeTable,
) -> Option<u64> {
    let rem = st.remaining_slots();
    if rem == 1 {
        if base_ub_cache.is_none() {
            *base_ub_cache = Some(compute_base_ub(st));
        }
        let base_ub = base_ub_cache.as_ref().unwrap();
        let lhs = base_ub.den.mul_u64(9);
        let rhs = base_ub.num.mul_u64(5);
        if lhs <= rhs {
            return None;
        }
        let diff = lhs.sub(&rhs);
        let (quot, rem_div) = lhs.div_rem(&diff);
        let mut q_min = quot.to_u128()?;
        if !rem_div.is_zero() {
            q_min = q_min.checked_add(1)?;
        }
        let cap_u64 = u64::try_from(q_min).ok()?.max(cursor);
        return Some(cap_u64);
    }

    if prime_cap_within_fast(st, base_ub_f64, base_ub_cache, d_1mod5, cursor, cursor, table) {
        return Some(cursor);
    }
    let mut lo = cursor;
    let mut hi = cursor.saturating_mul(2).max(cursor.saturating_add(10));

    let base_f64 = if base_ub_f64.is_finite() {
        base_ub_f64
    } else {
        if base_ub_cache.is_none() {
            *base_ub_cache = Some(compute_base_ub(st));
        }
        base_ub_cache.as_ref().unwrap().to_approx_f64()
    };
    if rem >= 1 && base_f64.is_finite() && base_f64 > 0.0 && base_f64 < 1.8 {
        let ratio = 1.8 / base_f64;
        let g = ratio.powf(1.0 / (rem as f64));
        if g > 1.0000001 {
            let p_est = (g / (g - 1.0)).ceil();
            if p_est.is_finite() && p_est > (cursor as f64) && p_est < 90_000_000.0 {
                let est = p_est as u64;
                let est_hi = (est.saturating_add(est / 4)).max(cursor.saturating_add(16));
                if est_hi <= 100_000_000
                    && prime_cap_within_fast(
                        st,
                        base_ub_f64,
                        base_ub_cache,
                        d_1mod5,
                        cursor,
                        est_hi,
                        table,
                    )
                {
                    hi = est_hi;
                    let est_lo = (est.saturating_sub(est / 4)).max(cursor);
                    if !prime_cap_within_fast(
                        st,
                        base_ub_f64,
                        base_ub_cache,
                        d_1mod5,
                        cursor,
                        est_lo,
                        table,
                    ) {
                        lo = est_lo;
                    }
                    while lo + 1 < hi {
                        let mid = lo + (hi - lo) / 2;
                        if prime_cap_within_fast(
                            st,
                            base_ub_f64,
                            base_ub_cache,
                            d_1mod5,
                            cursor,
                            mid,
                            table,
                        ) {
                            hi = mid;
                        } else {
                            lo = mid;
                        }
                    }
                    return Some(hi);
                }
            }
        }
    }

    while !prime_cap_within_fast(st, base_ub_f64, base_ub_cache, d_1mod5, cursor, hi, table) {
        lo = hi;
        hi = hi.saturating_mul(2);
        if hi > 100_000_000 {
            return None;
        }
    }
    while lo + 1 < hi {
        let mid = lo + (hi - lo) / 2;
        if prime_cap_within_fast(st, base_ub_f64, base_ub_cache, d_1mod5, cursor, mid, table) {
            hi = mid;
        } else {
            lo = mid;
        }
    }
    Some(hi)
}

fn solve_all_primes_chosen(
    st: &mut SearchState,
    table: &PrimeTable,
    mag: Option<&MagnitudeBound>,
    ctx: StealCtx<'_, '_>,
    stats: &mut CertStats,
) {
    let mut allowed_exps: Vec<(u128, Vec<u32>)> = Vec::new();
    let mut set_with_3: Vec<u128> = Vec::with_capacity(st.primes.len() + 1);
    set_with_3.push(3);
    for &p in st.primes.keys() {
        set_with_3.push(p);
    }
    let set_with_facs: Vec<(u128, Vec<(u128, u32)>)> = set_with_3
        .iter()
        .map(|&q| {
            let facs = if q == 2 {
                Vec::new()
            } else {
                factor_u128(q - 1, table)
            };
            (q, facs)
        })
        .collect();

    for (&p, &pst) in &st.primes {
        if let PrimeState::Free {
            min_e,
            forbid_v5,
            forced_v5,
        } = pst
        {
            let mut exps = Vec::new();
            let mut candidate_ds: Vec<u128> = Vec::new();
            for (q, qm1_facs) in &set_with_facs {
                if *q == p {
                    continue;
                }
                let ord = mult_order_prime_with_facs(p, *q, qm1_facs);
                if ord >= 3 && ord % 2 == 1 {
                    candidate_ds.push(ord);
                }
            }
            candidate_ds.sort_unstable();
            candidate_ds.dedup();

            for d in candidate_ds {
                if d - 1 < min_e as u128 {
                    continue;
                }
                if let Ok(e_u32) = u32::try_from(d - 1) {
                    let v3 = vp_sigma_prime_power(3, p, e_u32, table);
                    if st.v3_fixed + v3 > 2 {
                        continue;
                    }
                    let v5 = vp_sigma_prime_power(5, p, e_u32, table);
                    if (forbid_v5 && v5 > 0) || (forced_v5 && v5 == 0) {
                        continue;
                    }
                    if let Some(t5) = st.v5_target {
                        if st.v5_fixed + v5 > t5 {
                            continue;
                        }
                    }
                    if sigma_factors_inside_set(p, d, &set_with_3, &set_with_facs, st.v5_target) {
                        exps.push(e_u32);
                    }
                } else if sigma_factors_inside_set(p, d, &set_with_3, &set_with_facs, st.v5_target)
                {
                    stats.uncertified_leaves += 1;
                    return;
                }
            }

            if exps.is_empty() {
                stats.pruned_order_closure += 1;
                return;
            }
            allowed_exps.push((p, exps));
        }
    }

    allowed_exps.sort_by_key(|(_, exps)| exps.len());
    let (p_branch, exps) = &allowed_exps[0];
    for &e in exps {
        let mut child = st.clone();
        if apply_fix_prime(&mut child, *p_branch, e, table, mag, stats) {
            dfs_internal(&mut child, table, mag, ctx, stats);
        }
    }
}

fn sigma_factors_inside_set(
    p: u128,
    d: u128,
    s: &[u128],
    s_facs: &[(u128, Vec<(u128, u32)>)],
    v5_target: Option<u32>,
) -> bool {
    if d <= 200 {
        let exp = (d - 1) as u32;
        if let Some(val) = sigma_prime_power_u128(p, exp) {
            let mut rem = val;
            for &q in s {
                while rem % q == 0 {
                    rem /= q;
                }
            }
            return rem == 1;
        }
        let mut rem = sigma_prime_power_big(p, exp);
        for &q in s {
            let q_big = BigUint::from_u128(q);
            loop {
                let (quo, r) = rem.div_rem(&q_big);
                if r.is_zero() {
                    rem = quo;
                } else {
                    break;
                }
            }
        }
        return rem.is_one();
    }

    let mut log2_bound = 0.0f64;
    for (q_ref, qm1_facs) in s_facs {
        let q = *q_ref;
        if q == p {
            continue;
        }
        let f = mult_order_prime_with_facs(p, q, qm1_facs);
        if d % f != 0 {
            continue;
        }
        if q == 3 {
            log2_bound += (9.0f64).log2();
        } else if q == 5 {
            let Some(t5) = v5_target else {
                return true;
            };
            log2_bound += (t5 as f64) * (5.0f64).log2();
        } else if f == 1 {
            let v = vp_u128(d, q);
            log2_bound += (v as f64) * (q as f64).log2();
        } else {
            let Some(e_q) = vp_pow_minus_one_checked(p, f, q) else {
                return true;
            };
            let v_d = vp_u128(d / f, q);
            log2_bound += ((e_q + v_d) as f64) * (q as f64).log2();
        }
    }
    let log2_sigma_lb = ((d - 1) as f64) * (p as f64).log2();
    if log2_sigma_lb * (1.0 - 1e-11) > log2_bound + 4.0 {
        return false;
    }
    if d <= 2000 {
        let mut prod = BigUint::one();
        for (q_ref, qm1_facs) in s_facs {
            let q = *q_ref;
            if q == p {
                continue;
            }
            let f = mult_order_prime_with_facs(p, q, qm1_facs);
            if d % f != 0 {
                continue;
            }
            let max_v = if q == 3 {
                2
            } else if q == 5 {
                let Some(t5) = v5_target else {
                    return true;
                };
                t5
            } else if f == 1 {
                vp_u128(d, q)
            } else {
                let Some(e_q) = vp_pow_minus_one_checked(p, f, q) else {
                    return true;
                };
                e_q + vp_u128(d / f, q)
            };
            prod = prod.mul(&BigUint::from_u128(q).pow_u32(max_v));
        }
        let sigma_val = sigma_prime_power_big(p, (d - 1) as u32);
        return sigma_val <= prod;
    }
    true
}

/// Exact O(1) last-prime inversion when `rem == 1` and all existing primes are Fixed.
/// Target missing prime power P^{2a} satisfies sigma(P^{2a})/P^{2a} = U/V (reduced),
/// with gcd(sigma(P^{2a}), P^{2a}) = 1 => P^{2a} = V, sigma(P^{2a}) = U,
/// and 1/P < (U - V)/V < 1/(P - 1) => P = floor(V / (U - V)) + 1 uniquely.
fn invert_missing_prime_power(ratio: &BigRat) -> Result<Option<(u128, u32)>, ()> {
    let u = &ratio.num;
    let v = &ratio.den;
    if u <= v || *v < BigUint::from_u64(25) {
        return Ok(None);
    }
    let diff = u.sub(v);
    let (q, r) = v.div_rem(&diff);
    if r.is_zero() {
        return Ok(None);
    }
    let p_big = q.add(&BigUint::one());
    if p_big < BigUint::from_u64(5) {
        return Ok(None);
    }
    let mut rem_v = v.clone();
    let mut exp: u32 = 0;
    while !rem_v.is_one() {
        let (quo, rem) = rem_v.div_rem(&p_big);
        if !rem.is_zero() {
            return Ok(None);
        }
        exp += 1;
        rem_v = quo;
    }
    if exp < 2 || exp % 2 != 0 {
        return Ok(None);
    }
    let Some(p_u128) = p_big.to_u128() else {
        return Err(());
    };
    if !is_prime_u128(p_u128) {
        return Ok(None);
    }
    if sigma_prime_power_big(p_u128, exp) != *u {
        return Ok(None);
    }
    Ok(Some((p_u128, exp)))
}

fn solve_last_prime_exact(
    st: &SearchState,
    exact_rat: &BigRat,
    table: &PrimeTable,
    stats: &mut CertStats,
) {
    let needed = BigRat::from_big(exact_rat.den.mul_u64(9), exact_rat.num.mul_u64(5));
    match invert_missing_prime_power(&needed) {
        Err(()) => {
            stats.uncertified_leaves += 1;
        }
        Ok(None) => {
            stats.pruned_upper_bound += 1;
        }
        Ok(Some((p, exp))) => {
            if st.primes.contains_key(&p) {
                stats.pruned_upper_bound += 1;
                return;
            }
            let v3 = st.v3_fixed + vp_sigma_prime_power(3, p, exp, table);
            let v5 = st.v5_fixed + vp_sigma_prime_power(5, p, exp, table);
            let mod8 = (st.sigma_mod8_fixed * sigma_even_mod8(p, exp)) % 8;
            if v3 == 2 && Some(v5) == st.v5_target && mod8 == 5 {
                stats.solutions_found += 1;
                println!("FOUND FRIEND OF 10 (exact last-prime inversion): {:?} + ({}, {})", st.primes, p, exp);
            } else {
                stats.pruned_upper_bound += 1;
            }
        }
    }
}

fn print_cert_summary(label: &str, st: &CertStats, dt: f64) {
    println!(
        "{} | nodes = {:10} | ub = {:9} | lb = {:7} | v3 = {:6} | v5 = {:6} | mod8 = {:6} | forced = {:7} | order = {:7} | cap = {:6} | mag = {:7} | uncert = {} | sol = {} | {:.3}s",
        label,
        st.nodes_visited,
        st.pruned_upper_bound,
        st.pruned_lower_bound,
        st.pruned_v3,
        st.pruned_v5,
        st.pruned_mod8,
        st.pruned_forced_overflow,
        st.pruned_order_closure,
        st.pruned_prime_cap,
        st.pruned_magnitude,
        st.uncertified_leaves,
        st.solutions_found,
        dt
    );
}

pub fn run_certify_single(k: usize, table: &PrimeTable) -> CertStats {
    let t0 = Instant::now();
    let st = certify_omega(k, table);
    print_cert_summary(&format!("omega = {:2}", k), &st, t0.elapsed().as_secs_f64());
    st
}

pub fn run_certify_single_with_checkpoint(
    k: usize,
    ckpt_path: &Path,
    resume: bool,
    table: &PrimeTable,
) -> CertStats {
    let t0 = Instant::now();
    let st = certify_omega_checkpointed(k, ckpt_path, resume, table);
    print_cert_summary(&format!("omega = {:2}", k), &st, t0.elapsed().as_secs_f64());
    st
}

pub fn run_certify_magnitude(
    exp10: u32,
    min_omega: usize,
    max_omega: usize,
    table: &PrimeTable,
) -> CertStats {
    let t0_all = Instant::now();
    let mut grand = CertStats::default();
    for k in min_omega..=max_omega {
        let t0 = Instant::now();
        let st = certify_omega_magnitude(k, exp10, table);
        print_cert_summary(
            &format!("mag<=10^{} omega={:2}", exp10, k),
            &st,
            t0.elapsed().as_secs_f64(),
        );
        grand.merge(&st);
    }
    print_cert_summary(
        &format!("MAGNITUDE <= 10^{} (omega={}..={})", exp10, min_omega, max_omega),
        &grand,
        t0_all.elapsed().as_secs_f64(),
    );
    grand
}

pub fn run_certify_report(max_omega: usize, table: &PrimeTable) -> CertStats {
    let mut grand = CertStats::default();
    for k in 1..=max_omega {
        let st = run_certify_single(k, table);
        grand.merge(&st);
    }
    grand
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_certify_up_to_omega_7() {
        let table = PrimeTable::new(500_000);
        for k in 1..=7 {
            let st = certify_omega(k, &table);
            assert_eq!(st.uncertified_leaves, 0, "uncertified leaves at k={}", k);
            assert_eq!(st.solutions_found, 0, "unexpected solution at k={}", k);
        }
    }

    #[test]
    fn test_sigma_even_mod8_identity() {
        let primes = [5u128, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41];
        for &p in &primes {
            for a in 1u32..=6 {
                let s = sigma_prime_power_u128(p, 2 * a).unwrap();
                assert_eq!((s % 8) as u8, sigma_even_mod8(p, 2 * a));
            }
        }
    }

    #[test]
    fn test_invert_missing_prime_power() {
        for &(p, exp) in &[(13u128, 2u32), (31, 4), (71, 2), (104729, 2)] {
            let s = sigma_prime_power_big(p, exp);
            let d = BigUint::from_u128(p).pow_u32(exp);
            let rat = BigRat::from_big(s, d);
            assert_eq!(invert_missing_prime_power(&rat), Ok(Some((p, exp))));
        }
        let s15 = BigUint::from_u64(1 + 15 + 225);
        let d15 = BigUint::from_u64(225);
        assert_eq!(invert_missing_prime_power(&BigRat::from_big(s15, d15)), Ok(None));
    }

    #[test]
    fn test_f64_fast_path_agreement() {
        let table = PrimeTable::new(100_000);
        let mut seed = 0x9E37_79B9_7F4A_7C15u64;
        let mut next_rand = || -> u64 {
            seed ^= seed << 13;
            seed ^= seed >> 7;
            seed ^= seed << 17;
            seed
        };
        let ps = [5u128, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61];
        for case_i in 0..10_500usize {
            let mut st = SearchState {
                target_omega: 6 + (case_i % 5),
                max_c5_global: 5,
                primes: BTreeMap::new(),
                cursor: 7,
                v3_fixed: 0,
                v5_fixed: 0,
                v5_target: Some(1),
                sigma_mod8_fixed: 1,
            };
            let n_primes = 2 + (next_rand() as usize % (st.target_omega - 1));
            for j in 0..n_primes {
                let p = ps[(j + (next_rand() as usize % 3)) % ps.len()];
                let e = 2 + 2 * ((next_rand() % 6) as u32);
                if j % 2 == 0 {
                    st.primes.insert(p, PrimeState::Fixed(e));
                } else {
                    st.primes.insert(p, PrimeState::free(e));
                }
            }
            if st.primes.len() >= st.target_omega {
                st.target_omega = st.primes.len() + 1;
            }
            let lb_f64 = st.fast_lb_f64();
            if let Some(fast_ord) = fast_cmp_nine_fifths(lb_f64) {
                assert_eq!(
                    fast_ord,
                    st.lower_bound().cmp_nine_fifths(),
                    "LB mismatch on state {:?}",
                    st.primes
                );
            }
            if let Some(ub_f64) = st.fast_ub_f64(0, &table) {
                if let Some(fast_ord) = fast_cmp_nine_fifths(ub_f64) {
                    let exact = st.upper_bound(0, &table).unwrap().cmp_nine_fifths();
                    assert_eq!(fast_ord, exact, "UB mismatch on state {:?}", st.primes);
                }
            }
        }
        // Explicitly test a boundary case very close to 9/5 (= 1.8)
        let exact_18 = BigRat::from_u64s(9, 5);
        assert_eq!(fast_cmp_nine_fifths(exact_18.to_approx_f64()), None);
        assert_eq!(fast_cmp_nine_fifths(1.8 + 1e-12), None);
        assert_eq!(fast_cmp_nine_fifths(1.8 - 1e-12), None);
    }

    #[test]
    fn test_checkpoint_round_trip() {
        let table = PrimeTable::new(100_000);
        let tmp = std::env::temp_dir().join("solitary10_ckpt_test.json");
        let _ = fs::remove_file(&tmp);
        let s1 = certify_omega_checkpointed(6, &tmp, false, &table);
        assert!(tmp.exists());
        let s2 = certify_omega_checkpointed(6, &tmp, true, &table);
        assert_eq!(s1.nodes_visited, s2.nodes_visited);
        assert_eq!(s1.pruned_upper_bound, s2.pruned_upper_bound);
        assert_eq!(s1.pruned_lower_bound, s2.pruned_lower_bound);
        assert_eq!(s1.solutions_found, 0);
        let _ = fs::remove_file(&tmp);
    }

    #[test]
    fn test_magnitude_pruning_soundness() {
        let table = PrimeTable::new(100_000);
        // Any omega >= 6 friend has N >= (5*7*11*13*17*31)^2 = 6.957e12 > 10^12
        let st12 = certify_omega_magnitude(6, 12, &table);
        assert_eq!(st12.uncertified_leaves, 0);
        assert_eq!(st12.solutions_found, 0);
        assert!(st12.pruned_magnitude > 0);
        // Very high threshold 10^40 triggers zero magnitude prunes on omega=6
        let st40 = certify_omega_magnitude(6, 40, &table);
        assert_eq!(st40.pruned_magnitude, 0);
        assert_eq!(st40.uncertified_leaves, 0);
    }

    #[test]
    fn test_certify_magnitude_high_omega_no_uncert() {
        let table = PrimeTable::new(100_000);
        let st = certify_omega_magnitude(14, 43, &table);
        assert_eq!(st.uncertified_leaves, 0);
        assert_eq!(st.solutions_found, 0);
        assert!(st.pruned_magnitude > 0);
    }

    #[test]
    fn test_referee_regression_guards() {
        let table = PrimeTable::new(10_000);
        assert_eq!(table.next_prime_ge_checked(u64::MAX - 10), None);
        assert_eq!(
            table.next_prime_ge_checked(18_446_744_073_709_551_557),
            Some(18_446_744_073_709_551_557)
        );
        let tiny = BigRat::from_big(BigUint::one(), BigUint::from_u64(2).pow_u32(100));
        let approx = tiny.to_approx_f64();
        assert!(approx > 0.0 && approx < 1e-29);
        let mut st = SearchState {
            target_omega: 2,
            max_c5_global: 2,
            primes: BTreeMap::new(),
            cursor: 7,
            v3_fixed: 0,
            v5_fixed: 0,
            v5_target: Some(1),
            sigma_mod8_fixed: 1,
        };
        st.primes.insert(5, PrimeState::Fixed(2));
        st.primes.insert(31, PrimeState::free(2));
        let mut stats = CertStats::default();
        st.v5_fixed = 1;
        assert!(!apply_fix_prime(&mut st, 31, 2, &table, None, &mut stats));
        assert_eq!(stats.pruned_forced_overflow, 1);

        // Verify extract_new_factors_u128 matches exact factor_u128 on composite/prime-power cases
        let mut known = BTreeMap::new();
        known.insert(5u128, PrimeState::Fixed(12));
        known.insert(305_175_781u128, PrimeState::free(2));
        let phi_305 = phi5_div5_u128(305_175_781).unwrap();
        assert_eq!(
            extract_new_factors_u128(phi_305, &known, 1, true, true, None, &table),
            FactorExtract::Overflow
        );
        let p_big = 20_011u128;
        assert_eq!(
            extract_new_factors_u128(p_big * p_big, &known, 1, false, false, None, &table),
            FactorExtract::Ok(vec![p_big])
        );
        assert_eq!(
            extract_new_factors_u128(p_big * 20_021, &known, 1, false, false, None, &table),
            FactorExtract::Overflow
        );
        assert_eq!(
            extract_new_factors_u128(p_big * 20_021, &known, 2, false, false, None, &table),
            FactorExtract::Ok(vec![p_big, 20_021])
        );
    }

    #[test]
    fn test_fast_prime_cap_within_f64_agreement() {
        let table = PrimeTable::new(100_000);
        let mut seed = 0xD1B5_4A32_D192_ED03u64;
        let mut next_rand = || -> u64 {
            seed ^= seed << 13;
            seed ^= seed >> 7;
            seed ^= seed << 17;
            seed
        };
        let ps = [5u128, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43];
        for i in 0..2_500usize {
            let mut st = SearchState {
                target_omega: 7 + (i % 4),
                max_c5_global: 5,
                primes: BTreeMap::new(),
                cursor: 17 + (next_rand() % 500) * 2,
                v3_fixed: 0,
                v5_fixed: 0,
                v5_target: Some(1),
                sigma_mod8_fixed: 1,
            };
            let n_primes = 2 + (next_rand() as usize % 5);
            for j in 0..n_primes {
                let p = ps[(j + (next_rand() as usize % 3)) % ps.len()];
                let e = 2 + 2 * ((next_rand() % 5) as u32);
                if j % 2 == 0 {
                    st.primes.insert(p, PrimeState::Fixed(e));
                } else {
                    st.primes.insert(p, PrimeState::free(e));
                }
            }
            if st.primes.len() >= st.target_omega {
                st.target_omega = st.primes.len() + 1;
            }
            let base_ub = compute_base_ub(&st);
            let base_f64 = st.fast_base_ub_f64();
            let lim = st.cursor + (next_rand() % 1_000);
            let d = (next_rand() as usize) % (st.remaining_slots() + 1);
            if let Some(fast_res) =
                fast_prime_cap_within_f64(&st, base_f64, d, st.cursor, lim, &table)
            {
                let exact_res = prime_cap_within(&st, &base_ub, d, st.cursor, lim, &table);
                assert_eq!(fast_res, exact_res, "fast_prime_cap_within_f64 mismatch");
            }
        }
    }

    #[test]
    fn test_phi5_smooth_enum_agreement() {
        let s10_small = [11u128, 31, 41];
        let mut brute_small = Vec::new();
        for p in (11u64..200_000).step_by(10) {
            if !is_prime_u64(p) {
                continue;
            }
            let mut rem = phi5_div5_u128(p as u128).unwrap();
            for &q in &s10_small {
                while rem % q == 0 {
                    rem /= q;
                }
            }
            if rem == 1 {
                brute_small.push(p);
            }
        }
        let enum_small = enum_phi5_smooth_candidates(11, 200_000, &s10_small, 50_000).unwrap();
        assert_eq!(enum_small, brute_small);

        let lo_big = 200_988_111_522u64;
        let hi_big = 200_988_270_061u64;
        let s10_big = [11u128, 31, 52667];
        let mut brute_big = Vec::new();
        let mut c = lo_big + (11 - lo_big % 10) % 10;
        while c < hi_big {
            if is_prime_u64(c) {
                let mut rem = phi5_div5_big(c);
                for &q in &s10_big {
                    let qu = q as u64;
                    loop {
                        let (quo, r) = rem.div_rem_u64(qu);
                        if r == 0 {
                            rem = quo;
                        } else {
                            break;
                        }
                    }
                }
                if rem.is_one() {
                    brute_big.push(c);
                }
            }
            c += 10;
        }
        let enum_big = enum_phi5_smooth_candidates(lo_big, hi_big, &s10_big, 50_000).unwrap();
        assert_eq!(enum_big, brute_big);
    }

    #[test]
    fn test_phi5_small_factors_and_forbid_v5() {
        let table = PrimeTable::new(100_000);
        let f11 = phi5_small_factors_20k(11, &table);
        assert!(f11.contains(&3221));
        let f31 = phi5_small_factors_20k(31, &table);
        assert!(f31.contains(&11) && f31.contains(&17351));
        let f5_10 = phi5_small_factors_20k(12_207_031, &table);
        assert!(f5_10.contains(&131));
        for (w, facs) in [(11u64, f11), (31u64, f31), (12_207_031u64, f5_10)] {
            let big = phi5_div5_big(w);
            for q in facs {
                assert_eq!(big.div_rem_u64(q).1, 0, "q={} failed to divide Phi_5({})/5", q, w);
            }
        }
    }

    #[test]
    fn test_extract_new_factors_max_allowed_prime() {
        let table = PrimeTable::new(100_000);
        let mut known = BTreeMap::new();
        known.insert(5u128, PrimeState::Fixed(2));
        let phi_big = phi5_div5_u128(102_616_781).unwrap();
        assert_eq!(
            extract_new_factors_u128(
                phi_big,
                &known,
                1,
                true,
                true,
                Some(96_281_279_268),
                &table
            ),
            FactorExtract::Overflow
        );
        // Prime power p^4 where p < cap <= p^2 must NOT be falsely rejected as >= cap.
        let p_pow = 20_011u128.pow(4);
        assert_eq!(
            extract_new_factors_u128(p_pow, &known, 1, false, false, Some(100_000), &table),
            FactorExtract::Ok(vec![20_011])
        );
    }

    #[test]
    fn test_rem2_window_filter_soundness() {
        let table = PrimeTable::new(3_000_000);
        // Tight-gap scenario near rem = 2 eff ~ 1.14M, cap ~ 2.29M where gap ~ 1e-6..1e-18
        let mut base_primes = BTreeMap::new();
        base_primes.insert(5u128, PrimeState::Fixed(2));
        base_primes.insert(7u128, PrimeState::Free { min_e: 20, forbid_v5: false, forced_v5: false });
        base_primes.insert(13u128, PrimeState::Free { min_e: 16, forbid_v5: false, forced_v5: false });
        base_primes.insert(17u128, PrimeState::Free { min_e: 14, forbid_v5: false, forced_v5: false });
        base_primes.insert(23u128, PrimeState::Free { min_e: 14, forbid_v5: false, forced_v5: false });
        base_primes.insert(31u128, PrimeState::Free { min_e: 12, forbid_v5: true, forced_v5: false });
        base_primes.insert(1627u128, PrimeState::Free { min_e: 6, forbid_v5: false, forced_v5: false });
        let st = SearchState {
            target_omega: 9,
            max_c5_global: 3,
            primes: base_primes,
            cursor: 1_144_868,
            v3_fixed: 0,
            v5_fixed: 0,
            v5_target: Some(1),
            sigma_mod8_fixed: 7,
        };
        let lb = st.lower_bound();
        let ub = compute_base_ub(&st);
        let filter = Rem2WindowFilter::new(&lb, &ub, 1, None, false, false).expect("tight rem2 filter");

        let mut pruned_empty = 0usize;
        let idx0 = table.prime_index_ge(1_600_000);
        // Check 2,200 consecutive p8 primes (including any exact BigRat valid partner pairs)
        for &p8 in &table.primes[idx0..idx0 + 2_200] {
            if !filter.may_have_partner(p8, &table) {
                pruned_empty += 1;
                // Verify via exact BigRat that NO prime q > p8 can satisfy both lower & upper bounds
                let mut child_lb = st.clone();
                child_lb.primes.insert(p8 as u128, PrimeState::free(2));
                let clb = child_lb.lower_bound();
                let cub = compute_base_ub(&child_lb);
                if clb.cmp_nine_fifths() == Ordering::Less && cub.cmp_nine_fifths() == Ordering::Less {
                    let c_lhs_ub = cub.den.mul_u64(9);
                    let c_rhs_ub = cub.num.mul_u64(5);
                    let c_diff_ub = c_lhs_ub.sub(&c_rhs_ub);
                    let (q_hi_b, _) = c_lhs_ub.div_rem(&c_diff_ub);
                    let q_hi_ex = q_hi_b.to_u128().unwrap() as u64;
                    let c_lhs_lb = clb.den.mul_u64(9);
                    let c_rhs_lb = clb.num.mul_u64(5);
                    let c_diff_lb = c_lhs_lb.sub(&c_rhs_lb);
                    let (q_lo_b, _) = c_rhs_lb.div_rem(&c_diff_lb);
                    let q_lo_ex = (q_lo_b.to_u128().unwrap() as u64).saturating_add(1).max(p8 + 2);
                    let need_1mod5 = p8 % 5 != 1;
                    let mut iq = table.prime_index_ge(q_lo_ex);
                    while iq < table.primes.len() && table.primes[iq] <= q_hi_ex {
                        let q = table.primes[iq];
                        assert!(
                            need_1mod5 && q % 5 != 1,
                            "Rem2WindowFilter falsely pruned feasible pair (p8={}, q={})",
                            p8,
                            q
                        );
                        iq += 1;
                    }
                }
            }
        }
        assert!(pruned_empty > 100, "expected substantial window pruning on tight 1e-18 gap");

        // Explicit synthetic exact-hit pair with a tiny 1e-18 gap must NOT be pruned
        let hit_p8 = 1_500_007u64;
        let hit_p9 = 1_900_009u64;
        assert!(is_prime_u64(hit_p8) && is_prime_u64(hit_p9));
        let gap_pair = BigRat::from_u64s(hit_p8 + 1, hit_p8)
            .mul_u64s_raw(hit_p9 + 1, hit_p9);
        let nine_fifths = BigRat::from_u64s(9, 5);
        // base_lb = base_ub = (9/5) / ((p8+1)/p8 * (p9+1)/p9) slightly adjusted so (p8, p9) sits inside window
        let target_base = BigRat::from_big(
            nine_fifths.num.mul(&gap_pair.den),
            nine_fifths.den.mul(&gap_pair.num),
        );
        let f_hit = Rem2WindowFilter::new(&target_base, &target_base, 0, None, false, false).unwrap();
        assert!(f_hit.may_have_partner(hit_p8, &table));
    }

    #[test]
    fn test_rem2_two_slot_5witness_decomp() {
        let table = PrimeTable::new(100_000);
        let mut base_primes = BTreeMap::new();
        base_primes.insert(5u128, PrimeState::Fixed(2));
        base_primes.insert(
            7u128,
            PrimeState::Free {
                min_e: 20,
                forbid_v5: false,
                forced_v5: false,
            },
        );
        base_primes.insert(
            11u128,
            PrimeState::Free {
                min_e: 16,
                forbid_v5: true,
                forced_v5: false,
            },
        );
        base_primes.insert(
            13u128,
            PrimeState::Free {
                min_e: 16,
                forbid_v5: false,
                forced_v5: false,
            },
        );
        base_primes.insert(
            31u128,
            PrimeState::Free {
                min_e: 12,
                forbid_v5: true,
                forced_v5: false,
            },
        );
        base_primes.insert(
            97u128,
            PrimeState::Free {
                min_e: 10,
                forbid_v5: false,
                forced_v5: false,
            },
        );
        base_primes.insert(
            52361u128,
            PrimeState::Free {
                min_e: 4,
                forbid_v5: true,
                forced_v5: false,
            },
        );
        let st = SearchState {
            target_omega: 9,
            max_c5_global: 5,
            primes: base_primes,
            cursor: 102_507_528,
            v3_fixed: 0,
            v5_fixed: 0,
            v5_target: Some(1),
            sigma_mod8_fixed: 7,
        };
        let ub = compute_base_ub(&st);
        let (cap9, cands) = rem2_two_slot_case_a(&st, 102_507_528, 205_015_056, &ub, &table)
            .expect("rem2_two_slot_case_a should succeed with cap9");
        assert!(cap9 > 102_507_528);
        assert!(cands.is_empty());
    }

    #[test]
    fn test_rem2_case_b_mutual_phi5_filter() {
        assert!(is_phi5_smooth_over_plus(11, &[], 3221));
        assert!(!is_phi5_smooth_over_plus(11, &[], 3251));

        let table = PrimeTable::new(100_000);
        let mut base_primes = BTreeMap::new();
        base_primes.insert(5u128, PrimeState::Fixed(2));
        base_primes.insert(
            7u128,
            PrimeState::Free {
                min_e: 20,
                forbid_v5: false,
                forced_v5: false,
            },
        );
        base_primes.insert(
            11u128,
            PrimeState::Free {
                min_e: 16,
                forbid_v5: true,
                forced_v5: false,
            },
        );
        base_primes.insert(
            13u128,
            PrimeState::Free {
                min_e: 16,
                forbid_v5: false,
                forced_v5: false,
            },
        );
        base_primes.insert(
            31u128,
            PrimeState::Free {
                min_e: 12,
                forbid_v5: true,
                forced_v5: false,
            },
        );
        base_primes.insert(
            97u128,
            PrimeState::Free {
                min_e: 10,
                forbid_v5: false,
                forced_v5: false,
            },
        );
        base_primes.insert(
            52361u128,
            PrimeState::Free {
                min_e: 4,
                forbid_v5: true,
                forced_v5: false,
            },
        );
        let st = SearchState {
            target_omega: 9,
            max_c5_global: 5,
            primes: base_primes,
            cursor: 102_507_528,
            v3_fixed: 0,
            v5_fixed: 0,
            v5_target: Some(1),
            sigma_mod8_fixed: 7,
        };
        let lb = st.lower_bound();
        let ub = compute_base_ub(&st);
        let s10 = vec![11u128, 31, 52361];
        let filter = Rem2WindowFilter::new(&lb, &ub, 2, Some(s10), false, false).unwrap();

        let mut tested = 0usize;
        let mut survived = 0usize;
        let mut p8 = 150_000_001u64;
        while p8 <= 150_100_001 {
            tested += 1;
            if filter.may_have_partner(p8, &table) {
                survived += 1;
            }
            p8 += 10;
        }
        assert!(tested == 10_001);
        assert!(
            survived * 1000 <= tested,
            "expected >99.9% Case-B mutual Phi5 rejection, survived={}/{}",
            survived,
            tested
        );
    }

    #[test]
    fn test_solve_phi5_div5_big_exact_fast() {
        for &p in &[
            11u64,
            31,
            191,
            102_507_531,
            825_526_694_921_481,
            4_503_599_627_370_491,
        ] {
            let target = phi5_div5_big(p);
            let lo = p.saturating_sub(1_000_000).max(11);
            let hi = p + 1_000_000;
            assert_eq!(solve_phi5_div5_big_exact(&target, lo, hi), Some(p));
            // Non-hit +4 must return None without false positives
            let non_hit = target.add(&BigUint::from_u64(4));
            assert_eq!(solve_phi5_div5_big_exact(&non_hit, lo, hi), None);
        }
    }

    #[test]
    fn test_rem2_both_5witness_d1mod5_2() {
        let table = PrimeTable::new(100_000);
        let mut base_primes = BTreeMap::new();
        base_primes.insert(5u128, PrimeState::Fixed(6));
        base_primes.insert(
            7u128,
            PrimeState::Free {
                min_e: 20,
                forbid_v5: false,
                forced_v5: false,
            },
        );
        base_primes.insert(
            11u128,
            PrimeState::Free {
                min_e: 16,
                forbid_v5: true,
                forced_v5: false,
            },
        );
        base_primes.insert(
            13u128,
            PrimeState::Free {
                min_e: 16,
                forbid_v5: false,
                forced_v5: false,
            },
        );
        base_primes.insert(
            29u128,
            PrimeState::Free {
                min_e: 12,
                forbid_v5: false,
                forced_v5: false,
            },
        );
        base_primes.insert(
            19531u128,
            PrimeState::Free {
                min_e: 4,
                forbid_v5: true,
                forced_v5: false,
            },
        );
        base_primes.insert(
            102563u128,
            PrimeState::Free {
                min_e: 4,
                forbid_v5: false,
                forced_v5: false,
            },
        );
        let st = SearchState {
            target_omega: 9,
            max_c5_global: 5,
            primes: base_primes,
            cursor: 102_565,
            v3_fixed: 0,
            v5_fixed: 0,
            v5_target: Some(5),
            sigma_mod8_fixed: 7,
        };
        let eff_cursor = 12_500_000u64;
        let lb = st.lower_bound();
        let ub = compute_base_ub(&st);
        let s10: Vec<u128> = st
            .primes
            .keys()
            .copied()
            .filter(|&q| q % 10 == 1)
            .collect();
        let filter = Rem2WindowFilter::new(&lb, &ub, 2, Some(s10.clone()), true, true)
            .expect("d1mod5==2 filter");

        let mut cand_primes = Vec::new();
        let mut p8 = ((eff_cursor / 10) * 10 + 1).max(eff_cursor);
        let end = eff_cursor.saturating_add(500_000);
        while p8 <= end {
            if is_prime_u64(p8) {
                cand_primes.push(p8);
            }
            p8 += 10;
        }
        let t0 = Instant::now();
        let tested = cand_primes.len();
        let mut survived = 0usize;
        for p8 in cand_primes {
            if filter.may_have_partner(p8, &table) {
                survived += 1;
                assert!(
                    filter.p8_can_be_5witness_with_one_larger_prime(
                        p8,
                        &s10,
                        p8 + 2,
                        None,
                        p8 % 125 != 1,
                    ),
                    "accepted candidate p8={} failed 5-witness check",
                    p8
                );
            }
        }
        let elapsed_ms = t0.elapsed().as_secs_f64() * 1000.0;
        assert!(tested > 1_000, "expected >1000 primes tested, got {}", tested);
        assert!(
            survived * 1000 <= tested,
            "expected >99.9% rejection for require_both_5witness, survived={}/{}",
            survived,
            tested
        );
        assert!(
            elapsed_ms < 50.0,
            "expected <50 ms for 500k range scan, took {:.2} ms",
            elapsed_ms
        );

        // Also check the exact 104801 p_7 === 1 (mod 25, forbid_v5) branch finishes in < 50 ms
        let mut primes_104801 = BTreeMap::new();
        primes_104801.insert(5u128, PrimeState::Fixed(6));
        primes_104801.insert(7u128, PrimeState::free(20));
        primes_104801.insert(
            11u128,
            PrimeState::Free {
                min_e: 16,
                forbid_v5: true,
                forced_v5: false,
            },
        );
        primes_104801.insert(13u128, PrimeState::free(16));
        primes_104801.insert(29u128, PrimeState::free(12));
        primes_104801.insert(
            19531u128,
            PrimeState::Free {
                min_e: 4,
                forbid_v5: true,
                forced_v5: false,
            },
        );
        primes_104801.insert(
            104_801u128,
            PrimeState::Free {
                min_e: 4,
                forbid_v5: true,
                forced_v5: false,
            },
        );
        let mut st_104801 = SearchState {
            target_omega: 9,
            max_c5_global: 5,
            primes: primes_104801,
            cursor: 104_803,
            v3_fixed: 0,
            v5_fixed: 0,
            v5_target: Some(5),
            sigma_mod8_fixed: 7,
        };
        let mut st_stats = CertStats::default();
        let t1 = Instant::now();
        dfs_internal(&mut st_104801, &table, None, None, &mut st_stats);
        let ms_104801 = t1.elapsed().as_secs_f64() * 1000.0;
        assert_eq!(st_stats.uncertified_leaves, 0);
        assert_eq!(st_stats.solutions_found, 0);
        assert!(
            ms_104801 < 50.0,
            "expected <50 ms for 104801 branch with Mont64 + 1mod125, took {:.2} ms",
            ms_104801
        );
    }

    #[test]
    fn test_zsigmondy_mod25_125_min_new_1mod5() {
        let mut base_primes = BTreeMap::new();
        base_primes.insert(5u128, PrimeState::Fixed(6));
        base_primes.insert(7u128, PrimeState::free(20));
        base_primes.insert(
            11u128,
            PrimeState::Free {
                min_e: 16,
                forbid_v5: true,
                forced_v5: false,
            },
        );
        base_primes.insert(13u128, PrimeState::free(16));
        base_primes.insert(29u128, PrimeState::free(12));
        base_primes.insert(
            19531u128,
            PrimeState::Free {
                min_e: 4,
                forbid_v5: true,
                forced_v5: false,
            },
        );
        let st_rem3 = SearchState {
            target_omega: 9,
            max_c5_global: 5,
            primes: base_primes.clone(),
            cursor: 19_533,
            v3_fixed: 0,
            v5_fixed: 0,
            v5_target: Some(5),
            sigma_mod8_fixed: 7,
        };
        assert_eq!(st_rem3.min_new_1mod5(), Some(3));

        let mut primes_rem2 = base_primes.clone();
        primes_rem2.insert(102_859u128, PrimeState::free(4));
        let st_rem2 = SearchState {
            target_omega: 9,
            max_c5_global: 5,
            primes: primes_rem2,
            cursor: 102_861,
            v3_fixed: 0,
            v5_fixed: 0,
            v5_target: Some(5),
            sigma_mod8_fixed: 7,
        };
        assert_eq!(st_rem2.min_new_1mod5(), None);

        let mut primes_1mod25 = BTreeMap::new();
        primes_1mod25.insert(5u128, PrimeState::Fixed(6));
        primes_1mod25.insert(7u128, PrimeState::free(20));
        primes_1mod25.insert(
            11u128,
            PrimeState::Free {
                min_e: 16,
                forbid_v5: true,
                forced_v5: false,
            },
        );
        primes_1mod25.insert(13u128, PrimeState::free(16));
        primes_1mod25.insert(29u128, PrimeState::free(12));
        primes_1mod25.insert(
            101u128,
            PrimeState::Free {
                min_e: 4,
                forbid_v5: true,
                forced_v5: false,
            },
        );
        let st_with_1mod25 = SearchState {
            target_omega: 9,
            max_c5_global: 5,
            primes: primes_1mod25,
            cursor: 103,
            v3_fixed: 0,
            v5_fixed: 0,
            v5_target: Some(5),
            sigma_mod8_fixed: 7,
        };
        assert_eq!(st_with_1mod25.min_new_1mod5(), Some(2));
    }

    #[test]
    fn test_rem2_single_free_1mod5_split_101921() {
        let table = PrimeTable::new(100_000);
        let mut primes = BTreeMap::new();
        primes.insert(5u128, PrimeState::Fixed(6));
        primes.insert(7u128, PrimeState::free(20));
        primes.insert(
            11u128,
            PrimeState::Free {
                min_e: 16,
                forbid_v5: true,
                forced_v5: false,
            },
        );
        primes.insert(13u128, PrimeState::free(16));
        primes.insert(29u128, PrimeState::free(12));
        primes.insert(
            19531u128,
            PrimeState::Free {
                min_e: 4,
                forbid_v5: true,
                forced_v5: false,
            },
        );
        primes.insert(101_921u128, PrimeState::free(4));
        let mut st = SearchState {
            target_omega: 9,
            max_c5_global: 5,
            primes,
            cursor: 101_923,
            v3_fixed: 0,
            v5_fixed: 0,
            v5_target: Some(5),
            sigma_mod8_fixed: 7,
        };
        let mut stats = CertStats::default();
        let t0 = Instant::now();
        dfs_internal(&mut st, &table, None, None, &mut stats);
        let elapsed_ms = t0.elapsed().as_secs_f64() * 1000.0;
        assert_eq!(stats.uncertified_leaves, 0);
        assert_eq!(stats.solutions_found, 0);
        assert!(
            elapsed_ms < 50.0,
            "expected <50 ms for 101921 branch via rem=2 split, took {:.2} ms",
            elapsed_ms
        );
    }

    #[test]
    fn test_rem2_pole_prefix_split_54121_and_52361() {
        let table = PrimeTable::new(100_000);
        let run_case = |p7: u128, max_ms: f64| {
            let mut primes = BTreeMap::new();
            primes.insert(5u128, PrimeState::Fixed(2));
            primes.insert(7u128, PrimeState::free(20));
            primes.insert(
                11u128,
                PrimeState::Free {
                    min_e: 16,
                    forbid_v5: true,
                    forced_v5: false,
                },
            );
            primes.insert(13u128, PrimeState::free(16));
            primes.insert(
                31u128,
                PrimeState::Free {
                    min_e: 12,
                    forbid_v5: true,
                    forced_v5: false,
                },
            );
            primes.insert(97u128, PrimeState::free(10));
            primes.insert(
                p7,
                PrimeState::Free {
                    min_e: 4,
                    forbid_v5: true,
                    forced_v5: false,
                },
            );
            let mut st = SearchState {
                target_omega: 9,
                max_c5_global: 5,
                primes,
                cursor: (p7 as u64) + 2,
                v3_fixed: 0,
                v5_fixed: 0,
                v5_target: Some(1),
                sigma_mod8_fixed: 7,
            };
            let mut stats = CertStats::default();
            let t0 = Instant::now();
            dfs_internal(&mut st, &table, None, None, &mut stats);
            let ms = t0.elapsed().as_secs_f64() * 1000.0;
            assert_eq!(stats.uncertified_leaves, 0);
            assert_eq!(stats.solutions_found, 0);
            assert!(
                ms < max_ms,
                "expected <{:.0} ms for p7={}, took {:.2} ms",
                max_ms,
                p7,
                ms
            );
        };
        run_case(54_121, 250.0);
        run_case(52_361, 1_500.0);
    }

    #[test]
    fn test_rem4_small_free_split_omega10() {
        let table = PrimeTable::new(100_000);
        let mut primes = BTreeMap::new();
        primes.insert(5u128, PrimeState::Fixed(2));
        primes.insert(7u128, PrimeState::free(2));
        primes.insert(11u128, PrimeState::free(2));
        primes.insert(13u128, PrimeState::free(2));
        primes.insert(31u128, PrimeState::free(2));
        primes.insert(251u128, PrimeState::free(2));
        let mut st = SearchState {
            target_omega: 10,
            max_c5_global: 6,
            primes,
            cursor: 253,
            v3_fixed: 0,
            v5_fixed: 0,
            v5_target: Some(1),
            sigma_mod8_fixed: 7,
        };
        let mut stats = CertStats::default();
        let t0 = Instant::now();
        dfs_internal(&mut st, &table, None, None, &mut stats);
        let elapsed_ms = t0.elapsed().as_secs_f64() * 1000.0;
        assert_eq!(stats.uncertified_leaves, 0);
        assert_eq!(stats.solutions_found, 0);
        assert!(
            elapsed_ms < 4_500.0,
            "expected <4500 ms for rem=4 unsplit omega=10 branch, took {:.2} ms",
            elapsed_ms
        );
    }
}
