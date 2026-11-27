import Solitary10.Sigma
import Solitary10.Structural

namespace Solitary10

theorem pairwise_lt_range (n : Nat) : (List.range n).Pairwise (· < ·) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.pairwise_append]
    refine ⟨ih, by simp, ?_⟩
    intro a ha b hb
    rw [List.mem_range] at ha
    simp only [List.mem_singleton] at hb
    subst hb
    exact ha

/-- Smallest divisor `≥ 2` of `n` (equals `n` if `n < 2`). -/
def minDiv (n : Nat) : Nat :=
  let ds := (List.range (n + 1)).filter (fun d => d ≥ 2 && n % d == 0)
  match ds with
  | d :: _ => d
  | [] => n

theorem minDiv_spec {n : Nat} (hn : n ≥ 2) :
    IsPrime (minDiv n) ∧ minDiv n ∣ n ∧ ∀ d, d ≥ 2 → d ∣ n → minDiv n ≤ d := by
  have hmem_n : n ∈ (List.range (n + 1)).filter (fun d => d ≥ 2 && n % d == 0) := by
    rw [List.mem_filter, List.mem_range]
    exact ⟨Nat.lt_succ_self n, by simp [hn]⟩
  cases hds : (List.range (n + 1)).filter (fun d => d ≥ 2 && n % d == 0) with
  | nil => rw [hds] at hmem_n; cases hmem_n
  | cons p ps =>
    have hmin_eq : minDiv n = p := by unfold minDiv; simp [hds]
    rw [hmin_eq]
    have hp_mem : p ∈ (List.range (n + 1)).filter (fun d => d ≥ 2 && n % d == 0) := by
      rw [hds]; exact List.mem_cons_self
    rw [List.mem_filter, List.mem_range] at hp_mem
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hp_mem
    rcases hp_mem with ⟨_, hp_ge2, hp_mod⟩
    have hp_dvd : p ∣ n := Nat.dvd_of_mod_eq_zero hp_mod
    have hp_min : ∀ d, d ≥ 2 → d ∣ n → p ≤ d := by
      intro d hd2 hd_dvd
      by_cases hdn : d ≤ n
      · have hd_mem : d ∈ (List.range (n + 1)).filter (fun x => x ≥ 2 && n % x == 0) := by
          rw [List.mem_filter, List.mem_range]
          exact ⟨Nat.lt_succ_of_le hdn, by simp [hd2, Nat.mod_eq_zero_of_dvd hd_dvd]⟩
        rw [hds] at hd_mem
        have hpair : ((List.range (n + 1)).filter (fun x => x ≥ 2 && n % x == 0)).Pairwise (· < ·) :=
          List.Pairwise.filter _ (pairwise_lt_range (n + 1))
        rw [hds] at hpair
        rcases List.mem_cons.mp hd_mem with rfl | hd_ps
        · exact Nat.le_refl d
        · have := (List.pairwise_cons.mp hpair).1 d hd_ps
          omega
      · omega
    refine ⟨⟨hp_ge2, ?_⟩, hp_dvd, hp_min⟩
    intro d hd_p
    by_cases hd1 : d = 1
    · exact Or.inl hd1
    · right
      have hd0 : d ≠ 0 := by
        intro h0; subst h0; simp at hd_p; omega
      have hd2 : d ≥ 2 := by omega
      have hd_le : d ≤ p := Nat.le_of_dvd (by omega) hd_p
      have hp_le : p ≤ d := hp_min d hd2 (Nat.dvd_trans hd_p hp_dvd)
      omega

/-- Exact `p`-adic valuation `v_p(n)` for `p ≥ 2`, `n > 0`. -/
def vp (p n : Nat) : Nat :=
  if h : p ≥ 2 ∧ n > 0 ∧ n % p = 0 then
    1 + vp p (n / p)
  else
    0
termination_by n
decreasing_by
  exact Nat.div_lt_self h.2.1 h.1

theorem vp_pow_dvd (p n : Nat) (hp : p ≥ 2) (hn : n > 0) :
    p ^ vp p n ∣ n ∧ ¬ (p ∣ n / p ^ vp p n) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h : p ≥ 2 ∧ n > 0 ∧ n % p = 0
    · have hvp_eq : vp p n = 1 + vp p (n / p) := by
        conv => lhs; unfold vp
        simp [h]
      have hq_lt : n / p < n := Nat.div_lt_self h.2.1 h.1
      have hq_pos : n / p > 0 :=
        Nat.div_pos (Nat.le_of_dvd hn (Nat.dvd_of_mod_eq_zero h.2.2)) (by omega)
      have ih_res := ih (n / p) hq_lt hq_pos
      have hmul : p * (n / p) = n := Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero h.2.2)
      rw [hvp_eq]
      refine ⟨?_, ?_⟩
      · rw [Nat.add_comm, Nat.pow_succ, Nat.mul_comm]
        calc p * p ^ vp p (n / p) ∣ p * (n / p) := Nat.mul_dvd_mul_left p ih_res.1
          _ = n := hmul
      · have hdiv : n / (p ^ (1 + vp p (n / p))) = (n / p) / p ^ vp p (n / p) := by
          rw [Nat.add_comm, Nat.pow_succ, Nat.mul_comm, ← Nat.div_div_eq_div_mul]
        rw [hdiv]
        exact ih_res.2
    · have hvp_eq : vp p n = 0 := by
        conv => lhs; unfold vp
        simp [h]
      rw [hvp_eq]
      simp only [Nat.pow_zero, Nat.one_dvd, Nat.div_one, true_and]
      intro hdvd
      apply h
      exact ⟨hp, hn, Nat.mod_eq_zero_of_dvd hdvd⟩

/-- Uniqueness of `vp`: if `p^e ∣ n` and `¬ (p ∣ n / p^e)` for prime `p` and `n > 0`, then `e = vp p n`. -/
theorem vp_unique {p n e : Nat} (hp : IsPrime p) (hn : n > 0)
    (hdvd : p ^ e ∣ n) (hndvd : ¬ (p ∣ n / p ^ e)) : e = vp p n := by
  have hp2 := hp.1
  have hvp := vp_pow_dvd p n hp2 hn
  by_cases hlt : e < vp p n
  · exfalso
    have hpe1 : p ^ (e + 1) ∣ p ^ vp p n := Nat.pow_dvd_pow p hlt
    have hpe1_n : p ^ (e + 1) ∣ n := Nat.dvd_trans hpe1 hvp.1
    rcases hpe1_n with ⟨q, hq⟩
    have hpe_pos : p ^ e > 0 := Nat.pow_pos (by omega)
    have hdiv : n / p ^ e = p * q := by
      conv => lhs; arg 1; rw [hq]
      rw [Nat.pow_succ, Nat.mul_assoc]
      exact Nat.mul_div_cancel_left (p * q) hpe_pos
    exact hndvd ⟨q, hdiv⟩
  · by_cases hgt : vp p n < e
    · exfalso
      have hpe1 : p ^ (vp p n + 1) ∣ p ^ e := Nat.pow_dvd_pow p hgt
      have hpe1_n : p ^ (vp p n + 1) ∣ n := Nat.dvd_trans hpe1 hdvd
      rcases hpe1_n with ⟨q, hq⟩
      have hpe_pos : p ^ vp p n > 0 := Nat.pow_pos (by omega)
      have hdiv : n / p ^ vp p n = p * q := by
        conv => lhs; arg 1; rw [hq]
        rw [Nat.pow_succ, Nat.mul_assoc]
        exact Nat.mul_div_cancel_left (p * q) hpe_pos
      exact hvp.2 ⟨q, hdiv⟩
    · omega

/-- Additivity of `vp` for primes: `vp p (a * b) = vp p a + vp p b`. -/
theorem vp_mul {p a b : Nat} (hp : IsPrime p) (ha : a > 0) (hb : b > 0) :
    vp p (a * b) = vp p a + vp p b := by
  have hp2 := hp.1
  have ha_spec := vp_pow_dvd p a hp2 ha
  have hb_spec := vp_pow_dvd p b hp2 hb
  let ea := vp p a
  let eb := vp p b
  let ma := a / p ^ ea
  let mb := b / p ^ eb
  have hma_mul : p ^ ea * ma = a := Nat.mul_div_cancel' ha_spec.1
  have hmb_mul : p ^ eb * mb = b := Nat.mul_div_cancel' hb_spec.1
  have hpe_pos : p ^ (ea + eb) > 0 := Nat.pow_pos (by omega)
  have hmul_ab : a * b = p ^ (ea + eb) * (ma * mb) := by
    calc a * b = (p ^ ea * ma) * (p ^ eb * mb) := by rw [hma_mul, hmb_mul]
      _ = (p ^ ea * p ^ eb) * (ma * mb) := by
          rw [Nat.mul_assoc, Nat.mul_left_comm ma (p ^ eb) mb, ← Nat.mul_assoc]
      _ = p ^ (ea + eb) * (ma * mb) := by rw [← Nat.pow_add]
  have hdvd : p ^ (ea + eb) ∣ a * b := ⟨ma * mb, hmul_ab⟩
  have hdiv : (a * b) / p ^ (ea + eb) = ma * mb := by
    rw [hmul_ab]; exact Nat.mul_div_cancel_left (ma * mb) hpe_pos
  have hndvd : ¬ (p ∣ (a * b) / p ^ (ea + eb)) := by
    rw [hdiv]
    intro hpm
    rcases hp.dvd_mul hpm with h1 | h2
    · exact ha_spec.2 h1
    · exact hb_spec.2 h2
  exact (vp_unique hp (Nat.mul_pos ha hb) hdvd hndvd).symm

/-- Canonical strictly-increasing list of `(prime, exponent)` pairs of `n > 0`. -/
def factorList (n : Nat) : List (Nat × Nat) :=
  if h : n ≥ 2 then
    let _ := h
    let p := minDiv n
    let e := vp p n
    let m := n / p ^ e
    (p, e) :: factorList m
  else
    []
termination_by n
decreasing_by
  have hspec := minDiv_spec h
  have hp2 : minDiv n ≥ 2 := hspec.1.1
  have hn_pos : n > 0 := by omega
  have hpe_ge2 : 2 ≤ minDiv n ^ vp (minDiv n) n := by
    have he1 : 1 ≤ vp (minDiv n) n := by
      have hmod : n % minDiv n = 0 := Nat.mod_eq_zero_of_dvd hspec.2.1
      have hcond : minDiv n ≥ 2 ∧ n > 0 ∧ n % minDiv n = 0 := ⟨hp2, hn_pos, hmod⟩
      have hvp_eq : vp (minDiv n) n = 1 + vp (minDiv n) (n / minDiv n) := by
        conv => lhs; unfold vp
        simp [hcond]
      omega
    calc 2 ≤ minDiv n := hp2
      _ = minDiv n ^ 1 := (Nat.pow_one _).symm
      _ ≤ minDiv n ^ vp (minDiv n) n := Nat.pow_le_pow_right (by omega) he1
  exact Nat.div_lt_self hn_pos hpe_ge2

/-- Any prime divides its positive power. -/
theorem dvd_self_pow_pos {p e : Nat} (he : e ≥ 1) : p ∣ p ^ e := by
  cases e with
  | zero => omega
  | succ k => exact ⟨p ^ k, by rw [Nat.pow_succ, Nat.mul_comm]⟩

def listProdPow (l : List (Nat × Nat)) : Nat :=
  l.foldl (fun acc pe => acc * pe.1 ^ pe.2) 1

def listProdSigma (l : List (Nat × Nat)) : Nat :=
  l.foldl (fun acc pe => acc * sigma (pe.1 ^ pe.2)) 1

def listProdP (l : List (Nat × Nat)) : Nat :=
  l.foldl (fun acc pe => acc * pe.1) 1

def listProdSub1 (l : List (Nat × Nat)) : Nat :=
  l.foldl (fun acc pe => acc * (pe.1 - 1)) 1

theorem foldl_mul_init {α : Type} (f : α → Nat) (l : List α) (init : Nat) :
    l.foldl (fun acc x => acc * f x) init = init * l.foldl (fun acc x => acc * f x) 1 := by
  induction l generalizing init with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, Nat.one_mul]
    rw [ih (init * f x), ih (f x), Nat.mul_assoc]

theorem listProdPow_cons (pe : Nat × Nat) (l : List (Nat × Nat)) :
    listProdPow (pe :: l) = pe.1 ^ pe.2 * listProdPow l := by
  unfold listProdPow
  simp only [List.foldl_cons, Nat.one_mul]
  exact foldl_mul_init (fun x => x.1 ^ x.2) l (pe.1 ^ pe.2)

theorem listProdSigma_cons (pe : Nat × Nat) (l : List (Nat × Nat)) :
    listProdSigma (pe :: l) = sigma (pe.1 ^ pe.2) * listProdSigma l := by
  unfold listProdSigma
  simp only [List.foldl_cons, Nat.one_mul]
  exact foldl_mul_init (fun x => sigma (x.1 ^ x.2)) l (sigma (pe.1 ^ pe.2))

theorem listProdP_cons (pe : Nat × Nat) (l : List (Nat × Nat)) :
    listProdP (pe :: l) = pe.1 * listProdP l := by
  unfold listProdP
  simp only [List.foldl_cons, Nat.one_mul]
  exact foldl_mul_init (fun x => x.1) l pe.1

theorem listProdSub1_cons (pe : Nat × Nat) (l : List (Nat × Nat)) :
    listProdSub1 (pe :: l) = (pe.1 - 1) * listProdSub1 l := by
  unfold listProdSub1
  simp only [List.foldl_cons, Nat.one_mul]
  exact foldl_mul_init (fun x => x.1 - 1) l (pe.1 - 1)

theorem factorList_props (n : Nat) (hn : n > 0) :
    listProdPow (factorList n) = n ∧
    listProdSigma (factorList n) = sigma n ∧
    (∀ pe ∈ factorList n, IsPrime pe.1 ∧ pe.2 ≥ 1 ∧ pe.1 ^ pe.2 ∣ n ∧ pe.2 = vp pe.1 n) ∧
    (factorList n).Pairwise (fun a b => a.1 < b.1) ∧
    (∀ p, IsPrime p → p ∣ n → (p, vp p n) ∈ factorList n) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hn2 : n ≥ 2
    · have hfl : factorList n = (minDiv n, vp (minDiv n) n) :: factorList (n / minDiv n ^ vp (minDiv n) n) := by
        conv => lhs; unfold factorList
        simp [hn2]
      let p := minDiv n
      let e := vp p n
      let m := n / p ^ e
      have hspec := minDiv_spec hn2
      have hp : IsPrime p := hspec.1
      have hp2 : p ≥ 2 := hp.1
      have he1 : e ≥ 1 := by
        have hmod : n % p = 0 := Nat.mod_eq_zero_of_dvd hspec.2.1
        have hcond : p ≥ 2 ∧ n > 0 ∧ n % p = 0 := ⟨hp2, hn, hmod⟩
        have hvp_eq : vp p n = 1 + vp p (n / p) := by
          conv => lhs; unfold vp
          simp [hcond]
        show vp p n ≥ 1
        omega
      have hvp := vp_pow_dvd p n hp2 hn
      have hpe_dvd : p ^ e ∣ n := hvp.1
      have hnot_pm : ¬ (p ∣ m) := hvp.2
      have hpe_pos : p ^ e > 0 := Nat.pow_pos (by omega)
      have hm_pos : m > 0 := Nat.div_pos (Nat.le_of_dvd hn hpe_dvd) hpe_pos
      have hpe_ge2 : 2 ≤ p ^ e := by
        calc 2 ≤ p := hp2
          _ = p ^ 1 := (Nat.pow_one p).symm
          _ ≤ p ^ e := Nat.pow_le_pow_right (by omega) he1
      have hm_lt : m < n := Nat.div_lt_self hn hpe_ge2
      have hmul_eq : p ^ e * m = n := Nat.mul_div_cancel' hpe_dvd
      have hcop_pm : Nat.gcd p m = 1 := by
        rcases hp.2 _ (Nat.gcd_dvd_left p m) with h1 | hpeq
        · exact h1
        · exfalso; apply hnot_pm; rw [← hpeq]; exact Nat.gcd_dvd_right p m
      have hcop_pem : Nat.gcd (p ^ e) m = 1 := Nat.Coprime.pow_left e hcop_pm
      have ihm := ih m hm_lt hm_pos
      rw [hfl]
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · rw [listProdPow_cons, ihm.1, hmul_eq]
      · rw [listProdSigma_cons, ihm.2.1, ← sigma_mul_coprime (p ^ e) m hcop_pem, hmul_eq]
      · intro pe hmem
        rcases List.mem_cons.mp hmem with rfl | hmem_m
        · exact ⟨hp, he1, hpe_dvd, rfl⟩
        · have hm_pe := ihm.2.2.1 pe hmem_m
          have hcop_pe_p : Nat.gcd pe.1 p = 1 := by
            have hpe1_ge2 := hm_pe.1.1
            have hpe1_dvd_n : pe.1 ∣ n :=
              Nat.dvd_trans (Nat.dvd_trans (dvd_self_pow_pos hm_pe.2.1) hm_pe.2.2.1) ⟨p ^ e, by rw [Nat.mul_comm, hmul_eq]⟩
            have hp_le : p ≤ pe.1 := hspec.2.2 pe.1 hpe1_ge2 hpe1_dvd_n
            have hne : pe.1 ≠ p := by
              intro heq; apply hnot_pm; rw [← heq]
              exact Nat.dvd_trans (dvd_self_pow_pos hm_pe.2.1) hm_pe.2.2.1
            rcases hm_pe.1.2 _ (Nat.gcd_dvd_left pe.1 p) with h1 | hpeq
            · exact h1
            · exfalso
              have hpe_dvd_p : pe.1 ∣ p := by rw [← hpeq]; exact Nat.gcd_dvd_right pe.1 p
              rcases hp.2 _ hpe_dvd_p with h1 | hpp
              · omega
              · exact hne hpp
          have hvp_pe_pem : vp pe.1 (p ^ e) = 0 := by
            apply (vp_unique hm_pe.1 (by omega) (by simp) _).symm
            simp only [Nat.pow_zero, Nat.div_one]
            intro hdvd
            have hcop1 := Nat.Coprime.pow_right e hcop_pe_p
            have hpe1 : pe.1 ∣ 1 := Nat.Coprime.dvd_of_dvd_mul_left hcop1 (by rw [Nat.mul_one]; exact hdvd)
            have := Nat.eq_one_of_dvd_one hpe1
            have := hm_pe.1.1
            omega
          have hvp_n : vp pe.1 n = vp pe.1 m := by
            rw [← hmul_eq, vp_mul hm_pe.1 hpe_pos hm_pos, hvp_pe_pem, Nat.zero_add]
          exact ⟨hm_pe.1, hm_pe.2.1, Nat.dvd_trans hm_pe.2.2.1 ⟨p ^ e, by rw [Nat.mul_comm, hmul_eq]⟩, hm_pe.2.2.2.trans hvp_n.symm⟩
      · rw [List.pairwise_cons]
        refine ⟨?_, ihm.2.2.2.1⟩
        intro pe hmem_m
        have hm_pe := ihm.2.2.1 pe hmem_m
        have hpe1_ge2 : pe.1 ≥ 2 := hm_pe.1.1
        have hpe1_dvd_n : pe.1 ∣ n :=
          Nat.dvd_trans (Nat.dvd_trans (dvd_self_pow_pos hm_pe.2.1) hm_pe.2.2.1) ⟨p ^ e, by rw [Nat.mul_comm, hmul_eq]⟩
        have hp_le : p ≤ pe.1 := hspec.2.2 pe.1 hpe1_ge2 hpe1_dvd_n
        have hne : p ≠ pe.1 := by
          intro heq; apply hnot_pm; rw [heq]
          exact Nat.dvd_trans (dvd_self_pow_pos hm_pe.2.1) hm_pe.2.2.1
        omega
      · intro q hq hqn
        by_cases hqp : q = p
        · subst hqp; exact List.mem_cons_self
        · have hcop_qp : Nat.gcd q p = 1 := by
            rcases hq.2 _ (Nat.gcd_dvd_left q p) with h1 | hqeq
            · exact h1
            · exfalso
              have hqp_dvd : q ∣ p := by
                calc q = Nat.gcd q p := hqeq.symm
                  _ ∣ p := Nat.gcd_dvd_right q p
              rcases hp.2 _ hqp_dvd with h1 | hqp_eq
              · have := hq.1; omega
              · exact hqp hqp_eq
          have hcop_qpe : Nat.gcd q (p ^ e) = 1 := Nat.Coprime.pow_right e hcop_qp
          have hqm : q ∣ m := Nat.Coprime.dvd_of_dvd_mul_left hcop_qpe (hmul_eq.symm ▸ hqn)
          have hvp_qpe : vp q (p ^ e) = 0 := by
            apply (vp_unique hq hpe_pos (by simp) _).symm
            simp only [Nat.pow_zero, Nat.div_one]
            intro hdvd
            have hq1 : q ∣ 1 := Nat.Coprime.dvd_of_dvd_mul_left hcop_qpe (by rw [Nat.mul_one]; exact hdvd)
            have := Nat.eq_one_of_dvd_one hq1
            have := hq.1; omega
          have hvp_eq : vp q n = vp q m := by
            rw [← hmul_eq, vp_mul hq hpe_pos hm_pos, hvp_qpe, Nat.zero_add]
          rw [hvp_eq]
          exact List.mem_cons_of_mem _ (ihm.2.2.2.2 q hq hqm)
    · have hn1 : n = 1 := by omega
      subst hn1
      have hfl : factorList 1 = [] := by unfold factorList; simp
      rw [hfl]
      refine ⟨by decide, by decide, ?_, List.Pairwise.nil, ?_⟩
      · intro pe h; cases h
      · intro q hq hq1
        have := Nat.eq_one_of_dvd_one hq1
        have := hq.1
        omega

theorem sigma_global_ceiling_aux (fl : List (Nat × Nat)) (hne : fl ≠ [])
    (hall : ∀ pe ∈ fl, IsPrime pe.1 ∧ pe.2 ≥ 1) :
    listProdSigma fl * listProdSub1 fl < listProdPow fl * listProdP fl := by
  induction fl with
  | nil => contradiction
  | cons pe l ih =>
    have hpe := hall pe (by simp)
    have hbound : (pe.1 - 1) * sigma (pe.1 ^ pe.2) < pe.1 * pe.1 ^ pe.2 := by
      have h := sigma_prime_pow_bound pe.1 pe.2 hpe.1
      rwa [Nat.pow_succ, Nat.mul_comm (pe.1 ^ pe.2) pe.1] at h
    rw [listProdSigma_cons, listProdSub1_cons, listProdPow_cons, listProdP_cons]
    cases l with
    | nil =>
      have hs1 : listProdSigma [] = 1 := by decide
      have hs2 : listProdSub1 [] = 1 := by decide
      have hs3 : listProdPow [] = 1 := by decide
      have hs4 : listProdP [] = 1 := by decide
      rw [hs1, hs2, hs3, hs4]
      simpa [Nat.mul_comm] using hbound
    | cons pe2 l2 =>
      have ih_res := ih (by simp) (fun x hx => hall x (by simp [hx]))
      have hpos_tail : listProdPow (pe2 :: l2) * listProdP (pe2 :: l2) > 0 := by
        have hp_pow : ∀ xs : List (Nat × Nat), (∀ x ∈ xs, IsPrime x.1 ∧ x.2 ≥ 1) → listProdPow xs > 0 := by
          intro xs hxs
          induction xs with
          | nil => decide
          | cons y ys ihy =>
            rw [listProdPow_cons]
            have hy := (hxs y (by simp)).1.1
            exact Nat.mul_pos (Nat.pow_pos (by omega)) (ihy (fun z hz => hxs z (by simp [hz])))
        have hp_p : ∀ xs : List (Nat × Nat), (∀ x ∈ xs, IsPrime x.1 ∧ x.2 ≥ 1) → listProdP xs > 0 := by
          intro xs hxs
          induction xs with
          | nil => decide
          | cons y ys ihy =>
            rw [listProdP_cons]
            have hy := (hxs y (by simp)).1.1
            exact Nat.mul_pos (by omega) (ihy (fun z hz => hxs z (by simp [hz])))
        exact Nat.mul_pos (hp_pow _ (fun x hx => hall x (by simp [hx]))) (hp_p _ (fun x hx => hall x (by simp [hx])))
      have hlhs : (sigma (pe.1 ^ pe.2) * listProdSigma (pe2 :: l2)) * ((pe.1 - 1) * listProdSub1 (pe2 :: l2))
          = ((pe.1 - 1) * sigma (pe.1 ^ pe.2)) * (listProdSigma (pe2 :: l2) * listProdSub1 (pe2 :: l2)) := by
        calc (sigma (pe.1 ^ pe.2) * listProdSigma (pe2 :: l2)) * ((pe.1 - 1) * listProdSub1 (pe2 :: l2))
            = sigma (pe.1 ^ pe.2) * (listProdSigma (pe2 :: l2) * ((pe.1 - 1) * listProdSub1 (pe2 :: l2))) := Nat.mul_assoc _ _ _
          _ = sigma (pe.1 ^ pe.2) * ((pe.1 - 1) * (listProdSigma (pe2 :: l2) * listProdSub1 (pe2 :: l2))) := by
              rw [Nat.mul_left_comm (listProdSigma (pe2 :: l2)) (pe.1 - 1) (listProdSub1 (pe2 :: l2))]
          _ = (sigma (pe.1 ^ pe.2) * (pe.1 - 1)) * (listProdSigma (pe2 :: l2) * listProdSub1 (pe2 :: l2)) := (Nat.mul_assoc _ _ _).symm
          _ = ((pe.1 - 1) * sigma (pe.1 ^ pe.2)) * (listProdSigma (pe2 :: l2) * listProdSub1 (pe2 :: l2)) := by
              rw [Nat.mul_comm (sigma (pe.1 ^ pe.2)) (pe.1 - 1)]
      have hrhs : (pe.1 ^ pe.2 * listProdPow (pe2 :: l2)) * (pe.1 * listProdP (pe2 :: l2))
          = (pe.1 * pe.1 ^ pe.2) * (listProdPow (pe2 :: l2) * listProdP (pe2 :: l2)) := by
        calc (pe.1 ^ pe.2 * listProdPow (pe2 :: l2)) * (pe.1 * listProdP (pe2 :: l2))
            = pe.1 ^ pe.2 * (listProdPow (pe2 :: l2) * (pe.1 * listProdP (pe2 :: l2))) := Nat.mul_assoc _ _ _
          _ = pe.1 ^ pe.2 * (pe.1 * (listProdPow (pe2 :: l2) * listProdP (pe2 :: l2))) := by
              rw [Nat.mul_left_comm (listProdPow (pe2 :: l2)) pe.1 (listProdP (pe2 :: l2))]
          _ = (pe.1 ^ pe.2 * pe.1) * (listProdPow (pe2 :: l2) * listProdP (pe2 :: l2)) := (Nat.mul_assoc _ _ _).symm
          _ = (pe.1 * pe.1 ^ pe.2) * (listProdPow (pe2 :: l2) * listProdP (pe2 :: l2)) := by
              rw [Nat.mul_comm (pe.1 ^ pe.2) pe.1]
      rw [hlhs, hrhs]
      have hpos_s : (pe.1 - 1) * sigma (pe.1 ^ pe.2) > 0 := by
        have hge1 : sigma (pe.1 ^ pe.2) ≥ 1 := by
          rw [sigma_prime_pow pe.1 pe.2 hpe.1]
          have hmem1 : 1 ∈ (List.range (pe.2 + 1)).map (fun i => pe.1 ^ i) :=
            List.mem_map.mpr ⟨0, List.mem_range.mpr (Nat.zero_lt_succ _), Nat.pow_zero pe.1⟩
          exact le_sum_of_mem hmem1
        exact Nat.mul_pos (by have := hpe.1.1; omega) hge1
      have h1 := Nat.mul_lt_mul_of_pos_left ih_res hpos_s
      have h2 := Nat.mul_lt_mul_of_pos_right hbound hpos_tail
      exact Nat.lt_trans h1 h2

/-- Global abundancy ceiling: for `n ≥ 2`, `σ(n) * ∏(p - 1) < n * ∏ p`. -/
theorem sigma_global_ceiling (n : Nat) (hn : n ≥ 2) :
    sigma n * listProdSub1 (factorList n) < n * listProdP (factorList n) := by
  have hprops := factorList_props n (by omega)
  have hne : factorList n ≠ [] := by
    intro hemp
    have h1 := hprops.1
    rw [hemp] at h1
    have : listProdPow [] = 1 := by decide
    omega
  have hall : ∀ pe ∈ factorList n, IsPrime pe.1 ∧ pe.2 ≥ 1 := by
    intro pe h; have := hprops.2.2.1 pe h; exact ⟨this.1, this.2.1⟩
  have haux := sigma_global_ceiling_aux (factorList n) hne hall
  rwa [hprops.2.1, hprops.1] at haux

/-- Every exponent in the factorization of a friend of 10 is even (`e ≥ 2`). -/
theorem friend_factor_even {N p e : Nat} (hN : IsFriendOf10 N)
    (hmem : (p, e) ∈ factorList N) : e % 2 = 0 ∧ e ≥ 2 := by
  have hprops := factorList_props N hN.1
  have hpe := hprops.2.2.1 (p, e) hmem
  rcases friend_is_square hN with ⟨m, hm⟩
  have hm_pos : m > 0 := by
    by_cases hm0 : m = 0
    · subst hm0; have := hN.1; simp at hm; omega
    · exact Nat.pos_of_ne_zero hm0
  have hpe_vp : e = vp p N := hpe.2.2.2
  have hpe_p : IsPrime p := hpe.1
  have he_vp : e = 2 * vp p m := by
    rw [hpe_vp, hm, vp_mul hpe_p hm_pos hm_pos]
    omega
  have he1 : e ≥ 1 := hpe.2.1
  omega

theorem mod3_sigma_of_mod3_eq2 {p a : Nat} (hp : IsPrime p) (hmod : p % 3 = 2) :
    sigma (p ^ (2 * a)) % 3 = 1 := by
  have hpow : ∀ k, (p ^ (2 * k + 1)) % 3 = 2 := by
    intro k
    induction k with
    | zero => simpa using hmod
    | succ k ih =>
      have h2k : 2 * (k + 1) + 1 = (2 * k + 1) + 2 := by omega
      rw [h2k, Nat.pow_add, Nat.mul_mod, ih]
      have hp2 : (p ^ 2) % 3 = 1 := by
        rw [Nat.pow_two, Nat.mul_mod, hmod]
      rw [hp2]
  have hmul := sigma_prime_pow_mul_sub p (2 * a) hp
  have hmod_mul := congrArg (· % 3) hmul
  rw [Nat.add_mod, Nat.mul_mod, hpow a] at hmod_mul
  have hp1_mod : (p - 1) % 3 = 1 := by
    have hp2 : p ≥ 2 := hp.1
    omega
  rw [hp1_mod] at hmod_mul
  omega

theorem mod3_sigma_of_mod3_eq1 {p e : Nat} (hp : IsPrime p) (hmod : p % 3 = 1) :
    sigma (p ^ e) % 3 = (e + 1) % 3 := by
  rw [sigma_prime_pow p e hp]
  induction e with
  | zero => simp [List.range_succ, Nat.pow_zero]
  | succ e ih =>
    rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
    have hpe : (p ^ (e + 1)) % 3 = 1 := by
      clear ih
      induction (e + 1) with
      | zero => simp [Nat.pow_zero]
      | succ k ihk =>
        rw [Nat.pow_succ, Nat.mul_mod, ihk, hmod]
    rw [Nat.add_mod, ih, hpe]
    omega

theorem prime_dvd_listProdSigma {q : Nat} (hq : IsPrime q) :
    ∀ (l : List (Nat × Nat)), q ∣ listProdSigma l → ∃ pe ∈ l, q ∣ sigma (pe.1 ^ pe.2) := by
  intro l
  induction l with
  | nil =>
    intro hq1
    have : listProdSigma [] = 1 := by decide
    rw [this] at hq1
    have := Nat.eq_one_of_dvd_one hq1
    have := hq.1; omega
  | cons pe xs ih =>
    rw [listProdSigma_cons]
    intro hdvd
    rcases hq.dvd_mul hdvd with h1 | h2
    · exact ⟨pe, List.mem_cons_self, h1⟩
    · rcases ih h2 with ⟨pe', hmem', hdvd'⟩
      exact ⟨pe', List.mem_cons_of_mem _ hmem', hdvd'⟩

/-- Ward (2008) Theorem 2: any friend of 10 has a prime factor `p ≡ 1 (mod 3)`
    whose exact exponent `e` satisfies `e % 6 = 2`. -/
theorem friend_has_prime_one_mod_three {N : Nat} (hN : IsFriendOf10 N) :
    ∃ p e, IsPrime p ∧ (p, e) ∈ factorList N ∧ p % 3 = 1 ∧ e % 6 = 2 := by
  have hprops := factorList_props N hN.1
  have h9 : 9 ∣ sigma N := friend_sigma_div_nine hN
  have h3 : 3 ∣ listProdSigma (factorList N) := by
    rw [hprops.2.1]
    exact Nat.dvd_trans ⟨3, rfl⟩ h9
  rcases prime_dvd_listProdSigma prime_three (factorList N) h3 with ⟨⟨p, e⟩, hmem, h3s⟩
  have hpe := hprops.2.2.1 (p, e) hmem
  have heven := friend_factor_even hN hmem
  dsimp at hpe
  have hp5 : p ≥ 5 := friend_least_prime_five hN hpe.1 (Nat.dvd_trans (dvd_self_pow_pos hpe.2.1) hpe.2.2.1)
  have hp_mod3_ne0 : p % 3 ≠ 0 := by
    intro h0
    have h3p : 3 ∣ p := Nat.dvd_of_mod_eq_zero h0
    rcases hpe.1.2 3 h3p with h1 | h3eq <;> omega
  have hp_mod3_eq1 : p % 3 = 1 := by
    rcases Nat.lt_trichotomy (p % 3) 1 with h0 | h1 | h2
    · omega
    · exact h1
    · exfalso
      have hmod2 : p % 3 = 2 := by omega
      rcases Nat.mod_two_eq_zero_or_one e with he0 | he1
      · have he2 : e = 2 * (e / 2) := by omega
        dsimp at h3s
        rw [he2] at h3s
        have hm := mod3_sigma_of_mod3_eq2 (a := e / 2) hpe.1 hmod2
        rcases h3s with ⟨k, hk⟩
        omega
      · omega
  have he_mod3 : (e + 1) % 3 = 0 := by
    dsimp at h3s
    have hm := mod3_sigma_of_mod3_eq1 (e := e) hpe.1 hp_mod3_eq1
    rcases h3s with ⟨k, hk⟩
    omega
  refine ⟨p, e, hpe.1, hmem, hp_mod3_eq1, by omega⟩

/-- Modular periodicity of powers: if `a ^ period % q = 1` and `period > 0`,
    then `a ^ k % q = a ^ (k % period) % q`. -/
theorem pow_mod_period (a q period : Nat) (hpos : period > 0) (hper : a ^ period % q = 1) :
    ∀ k, a ^ k % q = a ^ (k % period) % q := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    by_cases hlt : k < period
    · rw [Nat.mod_eq_of_lt hlt]
    · have hge : k ≥ period := Nat.le_of_not_lt hlt
      have hk_eq : k = period + (k - period) := by omega
      have hsub_lt : k - period < k := by omega
      have hmod_eq : k % period = (k - period) % period := by
        conv => lhs; rw [hk_eq]
        rw [Nat.add_mod, Nat.mod_self, Nat.zero_add, Nat.mod_mod]
      conv => lhs; rw [hk_eq, Nat.pow_add, Nat.mul_mod, hper, Nat.one_mul, Nat.mod_mod]
      rw [ih (k - period) hsub_lt, hmod_eq]

/-- `a ∣ b → (x ^ a - 1) ∣ (x ^ b - 1)`. -/
theorem pow_sub_one_dvd_of_dvd {x a b : Nat} (hx : x ≥ 1) (hab : a ∣ b) :
    (x ^ a - 1) ∣ (x ^ b - 1) := by
  rcases hab with ⟨k, rfl⟩
  induction k with
  | zero => simp
  | succ k ih =>
    have hmul : a * (k + 1) = a * k + a := Nat.mul_succ a k
    rw [hmul, Nat.pow_add]
    have hxak : x ^ (a * k) ≥ 1 := Nat.pow_pos (by omega)
    have hxa : x ^ a ≥ 1 := Nat.pow_pos (by omega)
    have hxaka : x ^ (a * k) * x ^ a ≥ 1 := Nat.mul_pos hxak hxa
    have hid : x ^ (a * k) * x ^ a - 1 = (x ^ (a * k) - 1) * x ^ a + (x ^ a - 1) := by
      have h1 : (x ^ (a * k) - 1) * x ^ a + x ^ a = x ^ (a * k) * x ^ a := by
        calc (x ^ (a * k) - 1) * x ^ a + x ^ a
            = (x ^ (a * k) - 1) * x ^ a + 1 * x ^ a := by rw [Nat.one_mul]
          _ = (x ^ (a * k) - 1 + 1) * x ^ a := (Nat.add_mul _ _ _).symm
          _ = x ^ (a * k) * x ^ a := by rw [Nat.sub_add_cancel hxak]
      omega
    rw [hid]
    exact Nat.dvd_add (Nat.dvd_trans ih (Nat.dvd_mul_right _ _)) (Nat.dvd_refl _)

theorem prime_7 : IsPrime 7 := isPrime_of_isPrimeBool (by decide)
theorem prime_11 : IsPrime 11 := isPrime_of_isPrimeBool (by decide)
theorem prime_13 : IsPrime 13 := isPrime_of_isPrimeBool (by decide)
theorem prime_17 : IsPrime 17 := isPrime_of_isPrimeBool (by decide)
theorem prime_19 : IsPrime 19 := isPrime_of_isPrimeBool (by decide)
theorem prime_23 : IsPrime 23 := isPrime_of_isPrimeBool (by decide)
theorem prime_29 : IsPrime 29 := isPrime_of_isPrimeBool (by decide)
theorem prime_31 : IsPrime 31 := isPrime_of_isPrimeBool (by decide)
theorem prime_71 : IsPrime 71 := isPrime_of_isPrimeBool (by decide)

theorem not_dvd_sigma_five_pow_of_even_period {q period a : Nat}
    (hpos : period > 0) (heven : period % 2 = 0)
    (hper : 5 ^ period % q = 1)
    (hodd_check : ((List.range period).filter (fun r => r % 2 == 1 && 5 ^ r % q == 1)).isEmpty = true)
    (hq1 : q > 1) :
    ¬ (q ∣ sigma (5 ^ (2 * a))) := by
  intro hdvd
  have hmul := sigma_prime_pow_mul_sub 5 (2 * a) prime_five
  have hq_pow : 5 ^ (2 * a + 1) % q = 1 := by
    have : 4 * sigma (5 ^ (2 * a)) + 1 = 5 ^ (2 * a + 1) := hmul
    rcases hdvd with ⟨t, ht⟩
    rw [← this, ht]
    have hq_lt : 1 < q := hq1
    have : (4 * (q * t) + 1) % q = 1 := by
      rw [← Nat.mul_assoc, Nat.mul_comm 4 q, Nat.mul_assoc, Nat.add_mod, Nat.mul_mod_right, Nat.zero_add, Nat.mod_mod, Nat.mod_eq_of_lt hq_lt]
    exact this
  rw [pow_mod_period 5 q period hpos hper (2 * a + 1)] at hq_pow
  have hr_lt : (2 * a + 1) % period < period := Nat.mod_lt _ hpos
  have hr_odd : ((2 * a + 1) % period) % 2 = 1 := by
    have hdiv_mod : 2 * a + 1 = period * ((2 * a + 1) / period) + (2 * a + 1) % period :=
      (Nat.div_add_mod (2 * a + 1) period).symm
    have hpeven : (period * ((2 * a + 1) / period)) % 2 = 0 := by
      rw [Nat.mul_mod, heven, Nat.zero_mul]
    omega
  have hmem : (2 * a + 1) % period ∈ (List.range period).filter (fun r => r % 2 == 1 && 5 ^ r % q == 1) := by
    rw [List.mem_filter, List.mem_range]
    exact ⟨hr_lt, by simp [hr_odd, hq_pow]⟩
  cases hl : (List.range period).filter (fun r => r % 2 == 1 && 5 ^ r % q == 1) with
  | nil => rw [hl] at hmem; cases hmem
  | cons _ _ => rw [hl] at hodd_check; simp at hodd_check

/-- Elementary Zero-Zsigmondy Lemma: every friend of 10 has a prime factor `q ≥ 31`. -/
theorem friend_has_prime_ge_31 {N : Nat} (hN : IsFriendOf10 N) :
    ∃ q, IsPrime q ∧ q ∣ N ∧ q ≥ 31 := by
  have hprops := factorList_props N hN.1
  have h5_dvd : 5 ∣ N := friend_div_five hN
  have h5_mem := hprops.2.2.2.2 5 prime_five h5_dvd
  have h5_spec := hprops.2.2.1 (5, vp 5 N) h5_mem
  have h5_even := friend_factor_even hN h5_mem
  let e5 := vp 5 N
  have he5_2a : ∃ a, e5 = 2 * a ∧ a ≥ 1 := ⟨e5 / 2, by omega, by omega⟩
  rcases he5_2a with ⟨a, ha_eq, ha1⟩
  let m5 := N / 5 ^ e5
  have hm5_pos : m5 > 0 := Nat.div_pos (Nat.le_of_dvd hN.1 h5_spec.2.2.1) (Nat.pow_pos (by omega))
  have hvp5 := vp_pow_dvd 5 N (by omega) hN.1
  have hmul5 : 5 ^ e5 * m5 = N := Nat.mul_div_cancel' hvp5.1
  have hcop_5m : Nat.gcd 5 m5 = 1 := by
    rcases prime_five.2 _ (Nat.gcd_dvd_left 5 m5) with h1 | h5eq
    · exact h1
    · exfalso
      apply hvp5.2
      change 5 ∣ m5
      calc 5 = Nat.gcd 5 m5 := h5eq.symm
        _ ∣ m5 := Nat.gcd_dvd_right 5 m5
  have hcop_5em : Nat.gcd (5 ^ e5) m5 = 1 := Nat.Coprime.pow_left e5 hcop_5m
  have hsig_dvd : sigma (5 ^ e5) ∣ sigma N := by
    refine ⟨sigma m5, ?_⟩
    rw [← hmul5, sigma_mul_coprime (5 ^ e5) m5 hcop_5em]
  have hsig_9N : sigma (5 ^ e5) ∣ 9 * N :=
    Nat.dvd_trans hsig_dvd ⟨5, by rw [Nat.mul_comm (sigma N) 5]; exact hN.2.2.symm⟩
  have hmod3_s : sigma (5 ^ e5) % 3 = 1 := by
    rw [ha_eq]
    exact mod3_sigma_of_mod3_eq2 prime_five (by decide)
  have hcop_9s : Nat.gcd 9 (sigma (5 ^ e5)) = 1 := by
    have hg : Nat.gcd 9 (sigma (5 ^ e5)) ∣ 9 := Nat.gcd_dvd_left _ _
    have hle9 : Nat.gcd 9 (sigma (5 ^ e5)) ≤ 9 := Nat.le_of_dvd (by decide) hg
    have h9d : ∀ d ≤ 9, d ∣ 9 → d = 1 ∨ d = 3 ∨ d = 9 := by decide
    rcases h9d _ hle9 hg with h1 | h3 | h9
    · exact h1
    · exfalso; have h3s : 3 ∣ sigma (5 ^ e5) := by rw [← h3]; exact Nat.gcd_dvd_right _ _
      rcases h3s with ⟨t, ht⟩; omega
    · exfalso; have h9s : 9 ∣ sigma (5 ^ e5) := by rw [← h9]; exact Nat.gcd_dvd_right _ _
      rcases h9s with ⟨t, ht⟩; omega
  have hcop_s9 : Nat.Coprime (sigma (5 ^ e5)) 9 := by
    unfold Nat.Coprime
    rw [Nat.gcd_comm]
    exact hcop_9s
  have hs_dvd_N : sigma (5 ^ e5) ∣ N := Nat.Coprime.dvd_of_dvd_mul_left hcop_s9 hsig_9N
  -- Check cases 11 ∣ s, 19 ∣ s, or neither
  by_cases h11 : 11 ∣ sigma (5 ^ e5)
  · have hmul_s := sigma_prime_pow_mul_sub 5 e5 prime_five
    have h11_pow : 5 ^ (e5 + 1) % 11 = 1 := by
      rcases h11 with ⟨t, ht⟩
      rw [← hmul_s, ht, ← Nat.mul_assoc, Nat.mul_comm 4 11, Nat.mul_assoc]
      omega
    rw [pow_mod_period 5 11 5 (by decide) (by decide) (e5 + 1)] at h11_pow
    have h5_dvd_exp : 5 ∣ (e5 + 1) := by
      have hchk : ∀ r < 5, 5 ^ r % 11 = 1 → r = 0 := by decide
      have hr0 := hchk ((e5 + 1) % 5) (Nat.mod_lt _ (by decide)) h11_pow
      exact Nat.dvd_of_mod_eq_zero hr0
    have h55_dvd : (5 ^ 5 - 1) ∣ (5 ^ (e5 + 1) - 1) := pow_sub_one_dvd_of_dvd (by decide) h5_dvd_exp
    have h781_dvd : 781 ∣ sigma (5 ^ e5) := by
      have h4_eq1 : 5 ^ 5 - 1 = 4 * 781 := by decide
      have h4_eq2 : 5 ^ (e5 + 1) - 1 = 4 * sigma (5 ^ e5) := by
        rw [← hmul_s]
        exact Nat.add_sub_cancel ((5 - 1) * sigma (5 ^ e5)) 1
      rw [h4_eq1, h4_eq2] at h55_dvd
      exact Nat.dvd_of_mul_dvd_mul_left (by decide) h55_dvd
    have h71_dvd : 71 ∣ N := Nat.dvd_trans ⟨11, by decide⟩ (Nat.dvd_trans h781_dvd hs_dvd_N)
    exact ⟨71, prime_71, h71_dvd, by decide⟩
  · by_cases h19 : 19 ∣ sigma (5 ^ e5)
    · have hmul_s := sigma_prime_pow_mul_sub 5 e5 prime_five
      have h19_pow : 5 ^ (e5 + 1) % 19 = 1 := by
        rcases h19 with ⟨t, ht⟩
        rw [← hmul_s, ht, ← Nat.mul_assoc, Nat.mul_comm 4 19, Nat.mul_assoc]
        omega
      rw [pow_mod_period 5 19 9 (by decide) (by decide) (e5 + 1)] at h19_pow
      have h9_dvd_exp : 9 ∣ (e5 + 1) := by
        have hchk : ∀ r < 9, 5 ^ r % 19 = 1 → r = 0 := by decide
        have hr0 := hchk ((e5 + 1) % 9) (Nat.mod_lt _ (by decide)) h19_pow
        exact Nat.dvd_of_mod_eq_zero hr0
      have h3_dvd_exp : 3 ∣ (e5 + 1) := Nat.dvd_trans ⟨3, rfl⟩ h9_dvd_exp
      have h53_dvd : (5 ^ 3 - 1) ∣ (5 ^ (e5 + 1) - 1) := pow_sub_one_dvd_of_dvd (by decide) h3_dvd_exp
      have h31_dvd : 31 ∣ sigma (5 ^ e5) := by
        have h4_eq1 : 5 ^ 3 - 1 = 4 * 31 := by decide
        have h4_eq2 : 5 ^ (e5 + 1) - 1 = 4 * sigma (5 ^ e5) := by
          rw [← hmul_s]
          exact Nat.add_sub_cancel ((5 - 1) * sigma (5 ^ e5)) 1
        rw [h4_eq1, h4_eq2] at h53_dvd
        exact Nat.dvd_of_mul_dvd_mul_left (by decide) h53_dvd
      exact ⟨31, prime_31, Nat.dvd_trans h31_dvd hs_dvd_N, by decide⟩
    · have hs_ge31 : sigma (5 ^ e5) ≥ 31 := by
        rw [sigma_prime_pow 5 e5 prime_five]
        have hmem0 : 5 ^ 0 ∈ (List.range (e5 + 1)).map (fun i => 5 ^ i) :=
          List.mem_map.mpr ⟨0, List.mem_range.mpr (by omega), rfl⟩
        have hmem1 : 5 ^ 1 ∈ (List.range (e5 + 1)).map (fun i => 5 ^ i) :=
          List.mem_map.mpr ⟨1, List.mem_range.mpr (by omega), rfl⟩
        have hmem2 : 5 ^ 2 ∈ (List.range (e5 + 1)).map (fun i => 5 ^ i) :=
          List.mem_map.mpr ⟨2, List.mem_range.mpr (by omega), rfl⟩
        -- Since e5 ≥ 2, sum ≥ 5^0 + 5^1 + 5^2 = 31
        have hsub : [1, 5, 25].sum ≤ ((List.range (e5 + 1)).map (fun i => 5 ^ i)).sum := by
          apply sum_map_le_sum_of_nodup (l₁ := [1, 5, 25]) (f := id) (by decide) (fun _ _ _ _ h => h)
          intro x hx
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl | rfl
          · exact hmem0
          · exact hmem1
          · exact hmem2
        simp at hsub
        exact hsub
      let q := minDiv (sigma (5 ^ e5))
      have hq_spec := minDiv_spec (by omega : sigma (5 ^ e5) ≥ 2)
      have hq_N : q ∣ N := Nat.dvd_trans hq_spec.2.1 hs_dvd_N
      have hq_ge5 : q ≥ 5 := friend_least_prime_five hN hq_spec.1 hq_N
      have hs_dvd_2a : q ∣ sigma (5 ^ (2 * a)) := by
        show minDiv (sigma (5 ^ e5)) ∣ sigma (5 ^ (2 * a))
        rw [← ha_eq]
        exact hq_spec.2.1
      have hnot5 : q ≠ 5 := by
        intro hq5
        have h5s : 5 ∣ sigma (5 ^ e5) := by
          calc 5 = q := hq5.symm
            _ ∣ sigma (5 ^ e5) := hq_spec.2.1
        have hmul_s := sigma_prime_pow_mul_sub 5 e5 prime_five
        have h5p : 5 ∣ 5 ^ (e5 + 1) := Nat.dvd_trans ⟨5 ^ e5, by rw [Nat.pow_succ, Nat.mul_comm]⟩ (Nat.dvd_refl _)
        rcases h5s with ⟨t, ht⟩
        rcases h5p with ⟨u, hu⟩
        omega
      have hnot7 : q ≠ 7 := fun h =>
        not_dvd_sigma_five_pow_of_even_period (q := 7) (period := 6) (a := a)
          (by decide) (by decide) (by decide) (by decide) (by decide)
          (by calc 7 = q := h.symm
            _ ∣ sigma (5 ^ (2 * a)) := hs_dvd_2a)
      have hnot13 : q ≠ 13 := fun h =>
        not_dvd_sigma_five_pow_of_even_period (q := 13) (period := 4) (a := a)
          (by decide) (by decide) (by decide) (by decide) (by decide)
          (by calc 13 = q := h.symm
            _ ∣ sigma (5 ^ (2 * a)) := hs_dvd_2a)
      have hnot17 : q ≠ 17 := fun h =>
        not_dvd_sigma_five_pow_of_even_period (q := 17) (period := 16) (a := a)
          (by decide) (by decide) (by decide) (by decide) (by decide)
          (by calc 17 = q := h.symm
            _ ∣ sigma (5 ^ (2 * a)) := hs_dvd_2a)
      have hnot23 : q ≠ 23 := fun h =>
        not_dvd_sigma_five_pow_of_even_period (q := 23) (period := 22) (a := a)
          (by decide) (by decide) (by decide) (by decide) (by decide)
          (by calc 23 = q := h.symm
            _ ∣ sigma (5 ^ (2 * a)) := hs_dvd_2a)
      have hnot29 : q ≠ 29 := fun h =>
        not_dvd_sigma_five_pow_of_even_period (q := 29) (period := 14) (a := a)
          (by decide) (by decide) (by decide) (by decide) (by decide)
          (by calc 29 = q := h.symm
            _ ∣ sigma (5 ^ (2 * a)) := hs_dvd_2a)
      have hnot11 : q ≠ 11 := fun h => h11 (by
        calc 11 = q := h.symm
          _ ∣ sigma (5 ^ e5) := hq_spec.2.1)
      have hnot19 : q ≠ 19 := fun h => h19 (by
        calc 19 = q := h.symm
          _ ∣ sigma (5 ^ e5) := hq_spec.2.1)
      have hq31 : q ≥ 31 := by
        by_cases hlt : q < 31
        · exfalso
          have hcomp : ((List.range 31).all (fun x =>
              !(x ≥ 5 && x ≠ 5 && x ≠ 7 && x ≠ 11 && x ≠ 13 && x ≠ 17 && x ≠ 19 && x ≠ 23 && x ≠ 29) ||
              !isPrimeBool x)) = true := by decide
          have hmem_31 : q ∈ List.range 31 := List.mem_range.mpr hlt
          have hball := List.all_eq_true.mp hcomp q hmem_31
          have hb : isPrimeBool q = false := by
            cases hb_val : isPrimeBool q
            · rfl
            · exfalso
              simp [hb_val, hq_ge5, hnot5, hnot7, hnot11, hnot13, hnot17, hnot19, hnot23, hnot29] at hball
          have : ∃ d, d ≥ 2 ∧ d < q ∧ q % d = 0 := by
            unfold isPrimeBool at hb
            split at hb
            · omega
            · cases hfilt : (List.range (q + 1)).filter (fun d => d ≥ 2 && d < q && q % d == 0) with
              | nil => simp [hfilt] at hb
              | cons d ds =>
                have hd_mem : d ∈ (List.range (q + 1)).filter (fun d => d ≥ 2 && d < q && q % d == 0) := by
                  rw [hfilt]; exact List.mem_cons_self
                rw [List.mem_filter] at hd_mem
                simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hd_mem
                exact ⟨d, hd_mem.2.1.1, hd_mem.2.1.2, hd_mem.2.2⟩
          rcases this with ⟨d, hd2, hdq, hdmod⟩
          rcases hq_spec.1.2 d (Nat.dvd_of_mod_eq_zero hdmod) with h1 | hdp <;> omega
        · omega
      exact ⟨q, hq_spec.1, hq_N, hq31⟩

/-- Ratio monotonicity: if `2 ≤ a ≤ b`, then `b * (a - 1) ≤ a * (b - 1)`, i.e. `b / (b - 1) ≤ a / (a - 1)`. -/
theorem ratio_mono {a b : Nat} (ha : a ≥ 2) (hab : a ≤ b) :
    b * (a - 1) ≤ a * (b - 1) := by
  have h1 : b * (a - 1) + b = b * a := by
    calc b * (a - 1) + b = b * (a - 1) + b * 1 := by rw [Nat.mul_one]
      _ = b * (a - 1 + 1) := (Nat.mul_add _ _ _).symm
      _ = b * a := by rw [Nat.sub_add_cancel (by omega)]
  have h2 : a * (b - 1) + a = a * b := by
    calc a * (b - 1) + a = a * (b - 1) + a * 1 := by rw [Nat.mul_one]
      _ = a * (b - 1 + 1) := (Nat.mul_add _ _ _).symm
      _ = a * b := by rw [Nat.sub_add_cancel (by omega)]
  rw [Nat.mul_comm a b] at h2
  omega

/-- Any prime strictly greater than `p` gives a concrete lower bound on the next prime:
    5 < p -> p ≥ 7; 7 < p -> p ≥ 11; 11 < p -> p ≥ 13; 13 < p -> p ≥ 17. -/
theorem next_prime_ge {a b : Nat} (hb : IsPrime b) (hlt : a < b) :
    (a = 5 → b ≥ 7) ∧ (a = 7 → b ≥ 11) ∧ (a = 11 → b ≥ 13) ∧ (a = 13 → b ≥ 17) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro ha; subst ha
    by_cases h6 : b = 6
    · subst h6; rcases hb.2 2 ⟨3, rfl⟩ with h | h <;> omega
    · omega
  · intro ha; subst ha
    have h8 : b ≠ 8 := fun h => by subst h; rcases hb.2 2 ⟨4, rfl⟩ with h | h <;> omega
    have h9 : b ≠ 9 := fun h => by subst h; rcases hb.2 3 ⟨3, rfl⟩ with h | h <;> omega
    have h10 : b ≠ 10 := fun h => by subst h; rcases hb.2 2 ⟨5, rfl⟩ with h | h <;> omega
    omega
  · intro ha; subst ha
    have h12 : b ≠ 12 := fun h => by subst h; rcases hb.2 2 ⟨6, rfl⟩ with h | h <;> omega
    omega
  · intro ha; subst ha
    have h14 : b ≠ 14 := fun h => by subst h; rcases hb.2 2 ⟨7, rfl⟩ with h | h <;> omega
    have h15 : b ≠ 15 := fun h => by subst h; rcases hb.2 3 ⟨5, rfl⟩ with h | h <;> omega
    have h16 : b ≠ 16 := fun h => by subst h; rcases hb.2 2 ⟨8, rfl⟩ with h | h <;> omega
    omega

theorem next_prime_step {a minA b : Nat} (hb : IsPrime b) (hmin : minA ≤ a) (hlt : a < b) :
    (minA = 5 → b ≥ 7) ∧ (minA = 7 → b ≥ 11) ∧ (minA = 11 → b ≥ 13) ∧ (minA = 13 → b ≥ 17) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> intro hm <;> subst hm
  · by_cases ha5 : a = 5
    · exact (next_prime_ge hb hlt).1 ha5
    · omega
  · by_cases ha7 : a = 7
    · exact (next_prime_ge hb hlt).2.1 ha7
    · have ha8 : a ≥ 8 := by omega
      have hb9 : b ≥ 9 := by omega
      have h9 : b ≠ 9 := fun h => by subst h; rcases hb.2 3 ⟨3, rfl⟩ with h | h <;> omega
      have h10 : b ≠ 10 := fun h => by subst h; rcases hb.2 2 ⟨5, rfl⟩ with h | h <;> omega
      omega
  · by_cases ha11 : a = 11
    · exact (next_prime_ge hb hlt).2.2.1 ha11
    · omega
  · by_cases ha13 : a = 13
    · exact (next_prime_ge hb hlt).2.2.2 ha13
    · have ha14 : a ≥ 14 := by omega
      have hb15 : b ≥ 15 := by omega
      have h15 : b ≠ 15 := fun h => by subst h; rcases hb.2 3 ⟨5, rfl⟩ with h | h <;> omega
      have h16 : b ≠ 16 := fun h => by subst h; rcases hb.2 2 ⟨8, rfl⟩ with h | h <;> omega
      omega

theorem prod_ratio_bound_1 {p₁ : Nat} (h₁ : p₁ ≥ 31) :
    5 * p₁ ≤ 9 * (p₁ - 1) := by omega

theorem prod_ratio_bound_2 {p₁ p₂ : Nat} (h₁ : p₁ ≥ 5) (h₂ : p₂ ≥ 31) :
    5 * (p₁ * p₂) ≤ 9 * ((p₁ - 1) * (p₂ - 1)) := by
  have r1 := ratio_mono (by decide) h₁
  have r2 := ratio_mono (by decide) h₂
  -- p₁ * p₂ * (4 * 30) ≤ (5 * 31) * (p₁ - 1) * (p₂ - 1)
  have hm : (p₁ * p₂) * (4 * 30) ≤ (5 * 31) * ((p₁ - 1) * (p₂ - 1)) := by
    have hmul := Nat.mul_le_mul r1 r2
    calc (p₁ * p₂) * (4 * 30) = (p₁ * 4) * (p₂ * 30) := by
          rw [Nat.mul_assoc, Nat.mul_left_comm p₂ 4 30, ← Nat.mul_assoc]
      _ ≤ (5 * (p₁ - 1)) * (31 * (p₂ - 1)) := hmul
      _ = (5 * 31) * ((p₁ - 1) * (p₂ - 1)) := by
          rw [Nat.mul_assoc, Nat.mul_left_comm (p₁ - 1) 31 (p₂ - 1), ← Nat.mul_assoc]
  omega

theorem prod_ratio_bound_3 {p₁ p₂ p₃ : Nat} (h₁ : p₁ ≥ 5) (h₂ : p₂ ≥ 7) (h₃ : p₃ ≥ 31) :
    5 * (p₁ * p₂ * p₃) ≤ 9 * ((p₁ - 1) * (p₂ - 1) * (p₃ - 1)) := by
  have r1 := ratio_mono (by decide) h₁
  have r2 := ratio_mono (by decide) h₂
  have r3 := ratio_mono (by decide) h₃
  have h12 := Nat.mul_le_mul r1 r2
  have h123 := Nat.mul_le_mul h12 r3
  have hm : (p₁ * p₂ * p₃) * (4 * 6 * 30) ≤ (5 * 7 * 31) * ((p₁ - 1) * (p₂ - 1) * (p₃ - 1)) := by
    calc (p₁ * p₂ * p₃) * (4 * 6 * 30) = ((p₁ * 4) * (p₂ * 6)) * (p₃ * 30) := by
          simp only [Nat.mul_assoc, Nat.mul_left_comm]
      _ ≤ ((5 * (p₁ - 1)) * (7 * (p₂ - 1))) * (31 * (p₃ - 1)) := h123
      _ = (5 * 7 * 31) * ((p₁ - 1) * (p₂ - 1) * (p₃ - 1)) := by
          simp only [Nat.mul_assoc, Nat.mul_left_comm]
  omega

theorem prod_ratio_bound_4 {p₁ p₂ p₃ p₄ : Nat}
    (h₁ : p₁ ≥ 5) (h₂ : p₂ ≥ 7) (h₃ : p₃ ≥ 11) (h₄ : p₄ ≥ 31) :
    5 * (p₁ * p₂ * p₃ * p₄) ≤ 9 * ((p₁ - 1) * (p₂ - 1) * (p₃ - 1) * (p₄ - 1)) := by
  have r1 := ratio_mono (by decide) h₁
  have r2 := ratio_mono (by decide) h₂
  have r3 := ratio_mono (by decide) h₃
  have r4 := ratio_mono (by decide) h₄
  have h1234 := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul r1 r2) r3) r4
  have hm : (p₁ * p₂ * p₃ * p₄) * (4 * 6 * 10 * 30) ≤
      (5 * 7 * 11 * 31) * ((p₁ - 1) * (p₂ - 1) * (p₃ - 1) * (p₄ - 1)) := by
    calc (p₁ * p₂ * p₃ * p₄) * (4 * 6 * 10 * 30)
        = (((p₁ * 4) * (p₂ * 6)) * (p₃ * 10)) * (p₄ * 30) := by simp only [Nat.mul_assoc, Nat.mul_left_comm]
      _ ≤ (((5 * (p₁ - 1)) * (7 * (p₂ - 1))) * (11 * (p₃ - 1))) * (31 * (p₄ - 1)) := h1234
      _ = (5 * 7 * 11 * 31) * ((p₁ - 1) * (p₂ - 1) * (p₃ - 1) * (p₄ - 1)) := by
          simp only [Nat.mul_assoc, Nat.mul_left_comm]
  omega

theorem prod_ratio_bound_5 {p₁ p₂ p₃ p₄ p₅ : Nat}
    (h₁ : p₁ ≥ 5) (h₂ : p₂ ≥ 7) (h₃ : p₃ ≥ 11) (h₄ : p₄ ≥ 13) (h₅ : p₅ ≥ 31) :
    5 * (p₁ * p₂ * p₃ * p₄ * p₅) ≤ 9 * ((p₁ - 1) * (p₂ - 1) * (p₃ - 1) * (p₄ - 1) * (p₅ - 1)) := by
  have r1 := ratio_mono (by decide) h₁
  have r2 := ratio_mono (by decide) h₂
  have r3 := ratio_mono (by decide) h₃
  have r4 := ratio_mono (by decide) h₄
  have r5 := ratio_mono (by decide) h₅
  have h12345 := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul r1 r2) r3) r4) r5
  have hm : (p₁ * p₂ * p₃ * p₄ * p₅) * (4 * 6 * 10 * 12 * 30) ≤
      (5 * 7 * 11 * 13 * 31) * ((p₁ - 1) * (p₂ - 1) * (p₃ - 1) * (p₄ - 1) * (p₅ - 1)) := by
    calc (p₁ * p₂ * p₃ * p₄ * p₅) * (4 * 6 * 10 * 12 * 30)
        = ((((p₁ * 4) * (p₂ * 6)) * (p₃ * 10)) * (p₄ * 12)) * (p₅ * 30) := by
          simp only [Nat.mul_assoc, Nat.mul_left_comm]
      _ ≤ ((((5 * (p₁ - 1)) * (7 * (p₂ - 1))) * (11 * (p₃ - 1))) * (13 * (p₄ - 1))) * (31 * (p₅ - 1)) := h12345
      _ = (5 * 7 * 11 * 13 * 31) * ((p₁ - 1) * (p₂ - 1) * (p₃ - 1) * (p₄ - 1) * (p₅ - 1)) := by
          simp only [Nat.mul_assoc, Nat.mul_left_comm]
  omega

/-- Ward (2008) Theorem 1: every friend of 10 has at least 6 distinct prime factors (`ω(N) ≥ 6`). -/
theorem friend_omega_ge_6 {N : Nat} (hN : IsFriendOf10 N) :
    (factorList N).length ≥ 6 := by
  have hprops := factorList_props N hN.1
  have hceil := sigma_global_ceiling N (by have := friend_div_25 hN; rcases this with ⟨k, hk⟩; have := hN.1; omega)
  have h95 : 9 * listProdSub1 (factorList N) < 5 * listProdP (factorList N) := by
    have h1 : 9 * N * listProdSub1 (factorList N) < 5 * N * listProdP (factorList N) := by
      calc 9 * N * listProdSub1 (factorList N)
          = 5 * sigma N * listProdSub1 (factorList N) := by rw [hN.2.2]
        _ = 5 * (sigma N * listProdSub1 (factorList N)) := Nat.mul_assoc _ _ _
        _ < 5 * (N * listProdP (factorList N)) := Nat.mul_lt_mul_of_pos_left hceil (by omega)
        _ = 5 * N * listProdP (factorList N) := (Nat.mul_assoc _ _ _).symm
    have hN_pos : N > 0 := hN.1
    -- Cancel N > 0
    have hl : N * (9 * listProdSub1 (factorList N)) = 9 * N * listProdSub1 (factorList N) := by
      rw [← Nat.mul_assoc, Nat.mul_comm N 9]
    have hr : N * (5 * listProdP (factorList N)) = 5 * N * listProdP (factorList N) := by
      rw [← Nat.mul_assoc, Nat.mul_comm N 5]
    rw [← hl, ← hr] at h1
    exact Nat.lt_of_mul_lt_mul_left h1
  rcases friend_has_prime_ge_31 hN with ⟨q, hq, hqN, hq31⟩
  have hq_mem := hprops.2.2.2.2 q hq hqN
  have hpw := hprops.2.2.2.1
  have hall_p : ∀ pe ∈ factorList N, IsPrime pe.1 ∧ pe.1 ≥ 5 := by
    intro pe hmem
    have hs := hprops.2.2.1 pe hmem
    have hdvd : pe.1 ∣ N := Nat.dvd_trans (dvd_self_pow_pos hs.2.1) hs.2.2.1
    exact ⟨hs.1, friend_least_prime_five hN hs.1 hdvd⟩
  have hP_nil : listProdP [] = 1 := rfl
  have hS_nil : listProdSub1 [] = 1 := rfl
  by_cases hlen : (factorList N).length ≥ 6
  · exact hlen
  · exfalso
    -- Analyze cases length = 0, 1, 2, 3, 4, 5
    cases hfl : factorList N with
    | nil =>
      rw [hfl] at hq_mem; cases hq_mem
    | cons x1 l1 =>
      cases l1 with
      | nil =>
        have hx1_q : x1 = (q, vp q N) := by rw [hfl] at hq_mem; exact (List.mem_singleton.mp hq_mem).symm
        have hq_ge : x1.1 ≥ 31 := by rw [hx1_q]; exact hq31
        have hp_eq : listProdP [x1] = x1.1 := by rw [listProdP_cons, hP_nil, Nat.mul_one]
        have hs_eq : listProdSub1 [x1] = x1.1 - 1 := by rw [listProdSub1_cons, hS_nil, Nat.mul_one]
        rw [hfl, hp_eq, hs_eq] at h95
        have := prod_ratio_bound_1 hq_ge
        omega
      | cons x2 l2 =>
        rw [hfl] at hpw hall_p hq_mem h95
        have hpw1 := List.pairwise_cons.mp hpw
        have hpw2 := List.pairwise_cons.mp hpw1.2
        have hx1 := hall_p x1 (by simp)
        have hx2 := hall_p x2 (by simp)
        cases l2 with
        | nil =>
          have hx2_ge : x2.1 ≥ 31 := by
            rcases List.mem_cons.mp hq_mem with rfl | hrest
            · have := hpw1.1 x2 (by simp); omega
            · have : x2 = (q, vp q N) := (List.mem_singleton.mp hrest).symm
              rw [this]; exact hq31
          have hp_eq : listProdP [x1, x2] = x1.1 * x2.1 := by
            rw [listProdP_cons, listProdP_cons, hP_nil, Nat.mul_one]
          have hs_eq : listProdSub1 [x1, x2] = (x1.1 - 1) * (x2.1 - 1) := by
            rw [listProdSub1_cons, listProdSub1_cons, hS_nil, Nat.mul_one]
          rw [hp_eq, hs_eq] at h95
          have := prod_ratio_bound_2 hx1.2 hx2_ge
          omega
        | cons x3 l3 =>
          have hpw3 := List.pairwise_cons.mp hpw2.2
          have hx3 := hall_p x3 (by simp)
          have hx2_ge7 := (next_prime_step hx2.1 hx1.2 (hpw1.1 x2 (by simp))).1 rfl
          cases l3 with
          | nil =>
            have hx3_ge : x3.1 ≥ 31 := by
              rcases List.mem_cons.mp hq_mem with rfl | hrest
              · have := hpw1.1 x3 (by simp); omega
              · rcases List.mem_cons.mp hrest with rfl | hrest2
                · have := hpw2.1 x3 (by simp); omega
                · have : x3 = (q, vp q N) := (List.mem_singleton.mp hrest2).symm
                  rw [this]; exact hq31
            have hp_eq : listProdP [x1, x2, x3] = x1.1 * x2.1 * x3.1 := by
              rw [listProdP_cons, listProdP_cons, listProdP_cons, hP_nil, Nat.mul_one, ← Nat.mul_assoc]
            have hs_eq : listProdSub1 [x1, x2, x3] = (x1.1 - 1) * (x2.1 - 1) * (x3.1 - 1) := by
              rw [listProdSub1_cons, listProdSub1_cons, listProdSub1_cons, hS_nil, Nat.mul_one, ← Nat.mul_assoc]
            rw [hp_eq, hs_eq] at h95
            have := prod_ratio_bound_3 hx1.2 hx2_ge7 hx3_ge
            omega
          | cons x4 l4 =>
            have hpw4 := List.pairwise_cons.mp hpw3.2
            have hx4 := hall_p x4 (by simp)
            have hx3_ge11 := (next_prime_step hx3.1 hx2_ge7 (hpw2.1 x3 (by simp))).2.1 rfl
            cases l4 with
            | nil =>
              have hx4_ge : x4.1 ≥ 31 := by
                rcases List.mem_cons.mp hq_mem with rfl | hrest
                · have := hpw1.1 x4 (by simp); omega
                · rcases List.mem_cons.mp hrest with rfl | hrest2
                  · have := hpw2.1 x4 (by simp); omega
                  · rcases List.mem_cons.mp hrest2 with rfl | hrest3
                    · have := hpw3.1 x4 (by simp); omega
                    · have : x4 = (q, vp q N) := (List.mem_singleton.mp hrest3).symm
                      rw [this]; exact hq31
              have hp_eq : listProdP [x1, x2, x3, x4] = x1.1 * x2.1 * x3.1 * x4.1 := by
                rw [listProdP_cons, listProdP_cons, listProdP_cons, listProdP_cons, hP_nil, Nat.mul_one]
                simp only [Nat.mul_assoc]
              have hs_eq : listProdSub1 [x1, x2, x3, x4] = (x1.1 - 1) * (x2.1 - 1) * (x3.1 - 1) * (x4.1 - 1) := by
                rw [listProdSub1_cons, listProdSub1_cons, listProdSub1_cons, listProdSub1_cons, hS_nil, Nat.mul_one]
                simp only [Nat.mul_assoc]
              rw [hp_eq, hs_eq] at h95
              have := prod_ratio_bound_4 hx1.2 hx2_ge7 hx3_ge11 hx4_ge
              omega
            | cons x5 l5 =>
              have hpw5 := List.pairwise_cons.mp hpw4.2
              have hx5 := hall_p x5 (by simp)
              have hx4_ge13 := (next_prime_step hx4.1 hx3_ge11 (hpw3.1 x4 (by simp))).2.2.1 rfl
              cases l5 with
              | nil =>
                have hx5_ge : x5.1 ≥ 31 := by
                  rcases List.mem_cons.mp hq_mem with rfl | hrest
                  · have := hpw1.1 x5 (by simp); omega
                  · rcases List.mem_cons.mp hrest with rfl | hrest2
                    · have := hpw2.1 x5 (by simp); omega
                    · rcases List.mem_cons.mp hrest2 with rfl | hrest3
                      · have := hpw3.1 x5 (by simp); omega
                      · rcases List.mem_cons.mp hrest3 with rfl | hrest4
                        · have := hpw4.1 x5 (by simp); omega
                        · have : x5 = (q, vp q N) := (List.mem_singleton.mp hrest4).symm
                          rw [this]; exact hq31
                have hp_eq : listProdP [x1, x2, x3, x4, x5] = x1.1 * x2.1 * x3.1 * x4.1 * x5.1 := by
                  rw [listProdP_cons, listProdP_cons, listProdP_cons, listProdP_cons, listProdP_cons, hP_nil, Nat.mul_one]
                  simp only [Nat.mul_assoc]
                have hs_eq : listProdSub1 [x1, x2, x3, x4, x5] =
                    (x1.1 - 1) * (x2.1 - 1) * (x3.1 - 1) * (x4.1 - 1) * (x5.1 - 1) := by
                  rw [listProdSub1_cons, listProdSub1_cons, listProdSub1_cons, listProdSub1_cons, listProdSub1_cons, hS_nil, Nat.mul_one]
                  simp only [Nat.mul_assoc]
                rw [hp_eq, hs_eq] at h95
                have := prod_ratio_bound_5 hx1.2 hx2_ge7 hx3_ge11 hx4_ge13 hx5_ge
                omega
              | cons x6 l6 =>
                rw [hfl] at hlen
                simp at hlen

/-- Unconditional explicit magnitude lower bound: `N ≥ (5 * 7 * 11 * 13 * 17 * 31)^2 = 6957118393225`. -/
theorem friend_ge_explicit_bound {N : Nat} (hN : IsFriendOf10 N) :
    N ≥ 6957118393225 := by
  have hprops := factorList_props N hN.1
  have hlen := friend_omega_ge_6 hN
  have hpw := hprops.2.2.2.1
  rcases friend_has_prime_ge_31 hN with ⟨q, hq, hqN, hq31⟩
  have hq_mem := hprops.2.2.2.2 q hq hqN
  have hall_p : ∀ pe ∈ factorList N, IsPrime pe.1 ∧ pe.1 ≥ 5 ∧ pe.2 ≥ 2 := by
    intro pe hmem
    have hs := hprops.2.2.1 pe hmem
    have hdvd : pe.1 ∣ N := Nat.dvd_trans (dvd_self_pow_pos hs.2.1) hs.2.2.1
    exact ⟨hs.1, friend_least_prime_five hN hs.1 hdvd, (friend_factor_even hN hmem).2⟩
  -- Every factorList tail has listProdPow ≥ 1
  have hpow_ge1 : ∀ xs : List (Nat × Nat), (∀ pe ∈ xs, IsPrime pe.1 ∧ pe.1 ≥ 5 ∧ pe.2 ≥ 2) →
      listProdPow xs ≥ 1 := by
    intro xs hxs
    induction xs with
    | nil => decide
    | cons y ys ihy =>
      rw [listProdPow_cons]
      have hy := hxs y (by simp)
      have h1 : y.1 ^ y.2 ≥ 1 := Nat.pow_pos (by omega)
      exact Nat.mul_pos h1 (ihy (fun z hz => hxs z (by simp [hz])))
  -- Extract the first 6 elements of factorList N and note the max element is ≥ q ≥ 31
  cases hfl : factorList N with
  | nil => rw [hfl] at hlen; simp at hlen
  | cons x1 l1 => cases l1 with
    | nil => rw [hfl] at hlen; simp at hlen
    | cons x2 l2 => cases l2 with
      | nil => rw [hfl] at hlen; simp at hlen
      | cons x3 l3 => cases l3 with
        | nil => rw [hfl] at hlen; simp at hlen
        | cons x4 l4 => cases l4 with
          | nil => rw [hfl] at hlen; simp at hlen
          | cons x5 l5 => cases l5 with
            | nil => rw [hfl] at hlen; simp at hlen
            | cons x6 l6 =>
              rw [hfl] at hpw hall_p hq_mem
              have hpw1 := List.pairwise_cons.mp hpw
              have hpw2 := List.pairwise_cons.mp hpw1.2
              have hpw3 := List.pairwise_cons.mp hpw2.2
              have hpw4 := List.pairwise_cons.mp hpw3.2
              have hpw5 := List.pairwise_cons.mp hpw4.2
              have hpw6 := List.pairwise_cons.mp hpw5.2
              have hx1 := hall_p x1 (by simp)
              have hx2 := hall_p x2 (by simp)
              have hx3 := hall_p x3 (by simp)
              have hx4 := hall_p x4 (by simp)
              have hx5 := hall_p x5 (by simp)
              have hx6 := hall_p x6 (by simp)
              have hx2_ge7 := (next_prime_step hx2.1 hx1.2.1 (hpw1.1 x2 (by simp))).1 rfl
              have hx3_ge11 := (next_prime_step hx3.1 hx2_ge7 (hpw2.1 x3 (by simp))).2.1 rfl
              have hx4_ge13 := (next_prime_step hx4.1 hx3_ge11 (hpw3.1 x4 (by simp))).2.2.1 rfl
              have hx5_ge17 := (next_prime_step hx5.1 hx4_ge13 (hpw4.1 x5 (by simp))).2.2.2 rfl
              -- If q is in [x1..x6], then x6 ≥ q ≥ 31; if q is in l6, then x6 < q? No! Wait:
              -- if q is in l6, then x6 < q (from hpw6) so x6 ≥ 31? NO! Wait: if q ∈ l6, then q > x6,
              -- so the LAST element of l6 is ≥ 31, NOT necessarily x6!
              -- Even better: for ANY pe ∈ l6, pe.1^pe.2 ≥ 31^2 if q ∈ l6!
              -- Split by `q ∈ l6` vs `x6.1 ≥ 31`:
              have htail_bound : x6.1 ^ x6.2 * listProdPow l6 ≥ 31 ^ 2 := by
                by_cases hq_in_l6 : (q, vp q N) ∈ l6
                · have hq_in : (q, vp q N) ∈ l6 := hq_in_l6
                  -- Split l6 around (q, vp q N) or prove: if (q, e) ∈ xs and hall, then listProdPow xs ≥ q^e!
                  have hmem_pow_le : ∀ xs : List (Nat × Nat),
                      (∀ pe ∈ xs, IsPrime pe.1 ∧ pe.1 ≥ 5 ∧ pe.2 ≥ 2) →
                      ∀ pe ∈ xs, pe.1 ^ pe.2 ≤ listProdPow xs := by
                    intro xs hxs pe hmem
                    induction xs with
                    | nil => cases hmem
                    | cons y ys ihy =>
                      rw [listProdPow_cons]
                      rcases List.mem_cons.mp hmem with rfl | hys
                      · have h1 : listProdPow ys ≥ 1 := hpow_ge1 ys (fun z hz => hxs z (by simp [hz]))
                        calc pe.1 ^ pe.2 = pe.1 ^ pe.2 * 1 := (Nat.mul_one _).symm
                          _ ≤ pe.1 ^ pe.2 * listProdPow ys := Nat.mul_le_mul_left _ h1
                      · have ih_y := ihy (fun z hz => hxs z (by simp [hz])) hys
                        have hy_pos : y.1 ^ y.2 ≥ 1 := Nat.pow_pos (by have := (hxs y (by simp)).2.1; omega)
                        calc pe.1 ^ pe.2 ≤ listProdPow ys := ih_y
                          _ = 1 * listProdPow ys := (Nat.one_mul _).symm
                          _ ≤ y.1 ^ y.2 * listProdPow ys := Nat.mul_le_mul_right _ hy_pos
                  have hl6_ge : q ^ vp q N ≤ listProdPow l6 :=
                    hmem_pow_le l6 (fun z hz => hall_p z (by simp [hz])) (q, vp q N) hq_in
                  have hq_exp : vp q N ≥ 2 := (hall_p (q, vp q N) (by simp [hq_in])).2.2
                  have hq_sq : 31 ^ 2 ≤ q ^ vp q N := by
                    calc 31 ^ 2 ≤ q ^ 2 := Nat.pow_le_pow_left hq31 2
                      _ ≤ q ^ vp q N := Nat.pow_le_pow_right (by omega) hq_exp
                  have hx6_pos : x6.1 ^ x6.2 ≥ 1 := Nat.pow_pos (by omega)
                  calc 31 ^ 2 ≤ listProdPow l6 := Nat.le_trans hq_sq hl6_ge
                    _ = 1 * listProdPow l6 := (Nat.one_mul _).symm
                    _ ≤ x6.1 ^ x6.2 * listProdPow l6 := Nat.mul_le_mul_right _ hx6_pos
                · have hx6_ge31 : x6.1 ≥ 31 := by
                    rcases List.mem_cons.mp hq_mem with rfl | h1
                    · have := hpw1.1 x6 (by simp); omega
                    · rcases List.mem_cons.mp h1 with rfl | h2
                      · have := hpw2.1 x6 (by simp); omega
                      · rcases List.mem_cons.mp h2 with rfl | h3
                        · have := hpw3.1 x6 (by simp); omega
                        · rcases List.mem_cons.mp h3 with rfl | h4
                          · have := hpw4.1 x6 (by simp); omega
                          · rcases List.mem_cons.mp h4 with rfl | h5
                            · have := hpw5.1 x6 (by simp); omega
                            · rcases List.mem_cons.mp h5 with rfl | h6
                              · exact hq31
                              · contradiction
                  have hl6_ge1 : listProdPow l6 ≥ 1 := hpow_ge1 l6 (fun z hz => hall_p z (by simp [hz]))
                  have hx6_sq : 31 ^ 2 ≤ x6.1 ^ x6.2 := by
                    calc 31 ^ 2 ≤ x6.1 ^ 2 := Nat.pow_le_pow_left hx6_ge31 2
                      _ ≤ x6.1 ^ x6.2 := Nat.pow_le_pow_right (by omega) hx6.2.2
                  calc 31 ^ 2 ≤ x6.1 ^ x6.2 := hx6_sq
                    _ = x6.1 ^ x6.2 * 1 := (Nat.mul_one _).symm
                    _ ≤ x6.1 ^ x6.2 * listProdPow l6 := Nat.mul_le_mul_left _ hl6_ge1
              have hN_eq : N = x1.1 ^ x1.2 * (x2.1 ^ x2.2 * (x3.1 ^ x3.2 * (x4.1 ^ x4.2 * (x5.1 ^ x5.2 * (x6.1 ^ x6.2 * listProdPow l6))))) := by
                rw [← hprops.1, hfl]
                simp only [listProdPow_cons]
              have p1 : 5 ^ 2 ≤ x1.1 ^ x1.2 := Nat.le_trans (Nat.pow_le_pow_left hx1.2.1 2) (Nat.pow_le_pow_right (by omega) hx1.2.2)
              have p2 : 7 ^ 2 ≤ x2.1 ^ x2.2 := Nat.le_trans (Nat.pow_le_pow_left hx2_ge7 2) (Nat.pow_le_pow_right (by omega) hx2.2.2)
              have p3 : 11 ^ 2 ≤ x3.1 ^ x3.2 := Nat.le_trans (Nat.pow_le_pow_left hx3_ge11 2) (Nat.pow_le_pow_right (by omega) hx3.2.2)
              have p4 : 13 ^ 2 ≤ x4.1 ^ x4.2 := Nat.le_trans (Nat.pow_le_pow_left hx4_ge13 2) (Nat.pow_le_pow_right (by omega) hx4.2.2)
              have p5 : 17 ^ 2 ≤ x5.1 ^ x5.2 := Nat.le_trans (Nat.pow_le_pow_left hx5_ge17 2) (Nat.pow_le_pow_right (by omega) hx5.2.2)
              have hprod : 5 ^ 2 * (7 ^ 2 * (11 ^ 2 * (13 ^ 2 * (17 ^ 2 * 31 ^ 2)))) ≤ N := by
                rw [hN_eq]
                exact Nat.mul_le_mul p1 (Nat.mul_le_mul p2 (Nat.mul_le_mul p3 (Nat.mul_le_mul p4 (Nat.mul_le_mul p5 htail_bound))))
              have heval : 5 ^ 2 * (7 ^ 2 * (11 ^ 2 * (13 ^ 2 * (17 ^ 2 * 31 ^ 2)))) = 6957118393225 := by decide
              omega

/-- Exact 3-adic valuation upper bound: `27 ∤ σ(N)` (so `v_3(σ(N)) = 2`). -/
theorem friend_not_div_27_sigma {N : Nat} (hN : IsFriendOf10 N) : ¬ (27 ∣ sigma N) := by
  intro h27
  rcases h27 with ⟨k, hk⟩
  have heq := hN.2.2
  rw [hk] at heq
  have h3 : 3 ∣ N := ⟨5 * k, by omega⟩
  exact friend_not_div_three hN h3

/-- Exact mod-8 residue of `σ(N)`: for any friend of 10, `σ(N) ≡ 5 (mod 8)`. -/
theorem friend_sigma_mod_8 {N : Nat} (hN : IsFriendOf10 N) : sigma N % 8 = 5 := by
  rcases friend_is_square hN with ⟨m, hm⟩
  have hodd : ¬ (2 ∣ N) := friend_odd hN
  have hm_odd : m % 2 = 1 := by
    by_cases h2m : m % 2 = 0
    · exfalso; apply hodd
      have h2d : 2 ∣ m := Nat.dvd_of_mod_eq_zero h2m
      rw [hm]; exact Nat.dvd_trans h2d ⟨m, rfl⟩
    · omega
  have hN_mod8 : N % 8 = 1 := by
    rw [hm, Nat.mul_mod]
    have hm8 : m % 8 = 1 ∨ m % 8 = 3 ∨ m % 8 = 5 ∨ m % 8 = 7 := by omega
    rcases hm8 with h | h | h | h <;> simp [h]
  have heq := hN.2.2
  have hmod := congrArg (· % 8) heq
  rw [Nat.mul_mod, Nat.mul_mod 9 N 8, hN_mod8] at hmod
  omega

theorem pow_mod_base (p m k : Nat) : p ^ k % m = (p % m) ^ k % m := by
  induction k with
  | zero => simp
  | succ k ih =>
    simp [Nat.pow_succ, Nat.mul_mod, ih]

theorem mod5_sigma_of_mod5_eq1 {p e : Nat} (hp : IsPrime p) (hmod : p % 5 = 1) :
    sigma (p ^ e) % 5 = (e + 1) % 5 := by
  rw [sigma_prime_pow p e hp]
  induction e with
  | zero => simp [List.range_succ, Nat.pow_zero]
  | succ e ih =>
    rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
    have hpe : (p ^ (e + 1)) % 5 = 1 := by
      rw [pow_mod_base, hmod]
      simp
    rw [Nat.add_mod, ih, hpe]
    omega

theorem not_dvd_sigma_of_mod5_ne1 {p a : Nat} (hp : IsPrime p) (hne0 : p % 5 ≠ 0) (hne1 : p % 5 ≠ 1) :
    ¬ (5 ∣ sigma (p ^ (2 * a))) := by
  intro h5s
  have hmul := sigma_prime_pow_mul_sub p (2 * a) hp
  have hp_pow5 : p ^ (2 * a + 1) % 5 = 1 := by
    rcases h5s with ⟨t, ht⟩
    rw [← hmul, ht, ← Nat.mul_assoc, Nat.mul_comm (p - 1) 5, Nat.mul_assoc]
    omega
  rw [pow_mod_base p 5 (2 * a + 1)] at hp_pow5
  have hr : p % 5 = 2 ∨ p % 5 = 3 ∨ p % 5 = 4 := by omega
  have hper : (p % 5) ^ 4 % 5 = 1 := by
    rcases hr with h | h | h <;> rw [h] <;> decide
  rw [pow_mod_period (p % 5) 5 4 (by decide) hper (2 * a + 1)] at hp_pow5
  have hodd_r : (2 * a + 1) % 4 = 1 ∨ (2 * a + 1) % 4 = 3 := by omega
  rcases hr with h2 | h3 | h4 <;> rcases hodd_r with ho1 | ho3
  · rw [h2, ho1] at hp_pow5; contradiction
  · rw [h2, ho3] at hp_pow5; contradiction
  · rw [h3, ho1] at hp_pow5; contradiction
  · rw [h3, ho3] at hp_pow5; contradiction
  · rw [h4, ho1] at hp_pow5; contradiction
  · rw [h4, ho3] at hp_pow5; contradiction

/-- Every friend of 10 has a prime factor `p ≡ 1 (mod 10)` with exact exponent `e ≡ 4 (mod 10)`. -/
theorem friend_has_prime_one_mod_ten {N : Nat} (hN : IsFriendOf10 N) :
    ∃ p e, IsPrime p ∧ (p, e) ∈ factorList N ∧ p % 10 = 1 ∧ e % 10 = 4 := by
  have hprops := factorList_props N hN.1
  have h25 : 25 ∣ N := friend_div_25 hN
  have h5s : 5 ∣ sigma N := by
    rcases h25 with ⟨k, hk⟩
    have heq : 5 * sigma N = 9 * (25 * k) := by
      calc 5 * sigma N = 9 * N := hN.2.2
        _ = 9 * (25 * k) := by rw [hk]
    have hmul : sigma N = 45 * k := by omega
    exact ⟨9 * k, by omega⟩
  have h5l : 5 ∣ listProdSigma (factorList N) := by
    rw [hprops.2.1]
    exact h5s
  rcases prime_dvd_listProdSigma prime_five (factorList N) h5l with ⟨⟨p, e⟩, hmem, h5_sig⟩
  have hpe := hprops.2.2.1 (p, e) hmem
  dsimp at hpe h5_sig
  have heven := friend_factor_even hN hmem
  have hp5_ge : p ≥ 5 := friend_least_prime_five hN hpe.1 (Nat.dvd_trans (dvd_self_pow_pos hpe.2.1) hpe.2.2.1)
  have hp_ne5 : p ≠ 5 := by
    intro hp5
    subst hp5
    have hmul := sigma_prime_pow_mul_sub 5 e prime_five
    have h5p : 5 ∣ 5 ^ (e + 1) := dvd_self_pow_pos (by omega)
    rcases h5_sig with ⟨t, ht⟩
    rcases h5p with ⟨u, hu⟩
    omega
  have hp_mod5_ne0 : p % 5 ≠ 0 := by
    intro h0
    have h5p : 5 ∣ p := Nat.dvd_of_mod_eq_zero h0
    rcases hpe.1.2 5 h5p with h1 | h5eq <;> omega
  have hp_mod5_eq1 : p % 5 = 1 := by
    by_cases h1 : p % 5 = 1
    · exact h1
    · exfalso
      have he2 : e = 2 * (e / 2) := by omega
      rw [he2] at h5_sig
      exact not_dvd_sigma_of_mod5_ne1 hpe.1 hp_mod5_ne0 h1 h5_sig
  have hp_odd : p % 2 = 1 := by
    by_cases h2 : p % 2 = 0
    · exfalso
      have h2p : 2 ∣ p := Nat.dvd_of_mod_eq_zero h2
      rcases hpe.1.2 2 h2p with h1 | h2eq <;> omega
    · omega
  have hp_mod10 : p % 10 = 1 := by omega
  have he_mod5 : (e + 1) % 5 = 0 := by
    have hm := mod5_sigma_of_mod5_eq1 (e := e) hpe.1 hp_mod5_eq1
    rcases h5_sig with ⟨k, hk⟩
    omega
  refine ⟨p, e, hpe.1, hmem, hp_mod10, by omega⟩

/-- Every friend of 10 has a prime factor `p ≥ 11` with `p ^ 4 ∣ N`
    (so `m` in `N = 5^(2a) * m^2` is never squarefree). -/
theorem friend_has_fourth_power {N : Nat} (hN : IsFriendOf10 N) :
    ∃ p, IsPrime p ∧ p ≥ 11 ∧ p ^ 4 ∣ N := by
  rcases friend_has_prime_one_mod_ten hN with ⟨p, e, hp, hmem, hp10, he10⟩
  have hprops := factorList_props N hN.1
  have hpe := hprops.2.2.1 (p, e) hmem
  dsimp at hpe
  have hp2 := hp.1
  have hp11 : p ≥ 11 := by omega
  have he4 : e ≥ 4 := by omega
  exact ⟨p, hp, hp11, Nat.dvd_trans (Nat.pow_dvd_pow p he4) hpe.2.2.1⟩

end Solitary10
