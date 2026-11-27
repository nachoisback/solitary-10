import Solitary10.Sigma
import Solitary10.Structural
import Solitary10.OmegaSix

namespace Solitary10

theorem odd_pow_two_mod_8 {p : Nat} (hodd : p % 2 = 1) : (p ^ 2) % 8 = 1 := by
  rw [Nat.pow_two, Nat.mul_mod]
  have hp8 : p % 8 = 1 ∨ p % 8 = 3 ∨ p % 8 = 5 ∨ p % 8 = 7 := by omega
  rcases hp8 with h | h | h | h <;> simp [h]

theorem odd_pow_even_mod_8 {p k : Nat} (hodd : p % 2 = 1) : (p ^ (2 * k)) % 8 = 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h2 : 2 * (k + 1) = 2 * k + 2 := by omega
    rw [h2, Nat.pow_add, Nat.mul_mod, ih, odd_pow_two_mod_8 hodd]

theorem odd_pow_odd_mod_8 {p k : Nat} (hodd : p % 2 = 1) : (p ^ (2 * k + 1)) % 8 = p % 8 := by
  rw [Nat.pow_succ, Nat.mul_mod, odd_pow_even_mod_8 hodd, Nat.one_mul, Nat.mod_mod]

theorem sigma_prime_pow_succ_step (p e : Nat) (hp : IsPrime p) :
    sigma (p ^ (e + 1)) = sigma (p ^ e) + p ^ (e + 1) := by
  rw [sigma_prime_pow p (e + 1) hp, sigma_prime_pow p e hp,
    List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]

/-- Exact mod-8 formula for `σ(p^(2a))` for any odd prime `p`:
    `σ(p^(2a)) ≡ 1 + a * (p + 1) (mod 8)`. -/
theorem sigma_prime_pow_even_mod_8 {p a : Nat} (hp : IsPrime p) (hodd : p % 2 = 1) :
    sigma (p ^ (2 * a)) % 8 = (1 + a * (p + 1)) % 8 := by
  induction a with
  | zero =>
    simp [sigma_one]
  | succ a ih =>
    have hstep1 : sigma (p ^ (2 * a + 1)) = sigma (p ^ (2 * a)) + p ^ (2 * a + 1) :=
      sigma_prime_pow_succ_step p (2 * a) hp
    have hstep2 : sigma (p ^ (2 * (a + 1))) = sigma (p ^ (2 * a + 1)) + p ^ (2 * (a + 1)) := by
      have h2 : 2 * (a + 1) = (2 * a + 1) + 1 := by omega
      rw [h2]
      exact sigma_prime_pow_succ_step p (2 * a + 1) hp
    rw [hstep2, hstep1]
    have hm1 := odd_pow_odd_mod_8 (k := a) hodd
    have hm2 := odd_pow_even_mod_8 (k := a + 1) hodd
    have hmul : (a + 1) * (p + 1) = a * (p + 1) + (p + 1) := by
      rw [Nat.add_mul, Nat.one_mul]
    rw [Nat.add_mod, Nat.add_mod (sigma (p ^ (2 * a))) (p ^ (2 * a + 1)) 8, ih, hm1, hm2]
    rw [hmul]
    omega

/-- Exact mod-4 residue of `σ(p^(2a))` for any odd prime `p`:
    `σ(p^(2a)) ≡ 3 (mod 4)` iff `p ≡ 1 (mod 4)` and `a` is odd; otherwise `σ(p^(2a)) ≡ 1 (mod 4)`. -/
theorem sigma_prime_pow_even_mod_4 {p a : Nat} (hp : IsPrime p) (hodd : p % 2 = 1) :
    sigma (p ^ (2 * a)) % 4 = if p % 4 = 1 ∧ a % 2 = 1 then 3 else 1 := by
  have hmod8 := sigma_prime_pow_even_mod_8 (a := a) hp hodd
  have hmod4 : sigma (p ^ (2 * a)) % 4 = (1 + a * (p + 1)) % 4 := by
    have h48 : ∀ x, x % 4 = (x % 8) % 4 := fun x => by omega
    rw [h48 (sigma (p ^ (2 * a))), hmod8]
    omega
  rw [hmod4]
  have hp4 : p % 4 = 1 ∨ p % 4 = 3 := by omega
  have ha2 : a % 2 = 0 ∨ a % 2 = 1 := Nat.mod_two_eq_zero_or_one a
  rcases hp4 with hp1 | hp3
  · have hpp : (p + 1) % 4 = 2 := by omega
    rcases ha2 with ha0 | ha1
    · have ha_even : ∃ q, a = 2 * q := ⟨a / 2, by omega⟩
      rcases ha_even with ⟨q, rfl⟩
      have hmul : (2 * q * (p + 1)) % 4 = 0 := by
        have hq_eq : 2 * q * (p + 1) = q * (2 * (p + 1)) := by
          calc 2 * q * (p + 1) = q * 2 * (p + 1) := by rw [Nat.mul_comm 2 q]
            _ = q * (2 * (p + 1)) := Nat.mul_assoc q 2 (p + 1)
        have h2p : (2 * (p + 1)) % 4 = 0 := by omega
        rw [hq_eq, Nat.mul_mod, h2p, Nat.mul_zero]
      have hres : (1 + 2 * q * (p + 1)) % 4 = 1 := by
        rw [Nat.add_mod, hmul]
      simp [hp1, ha0, hres]
    · have ha_odd : ∃ q, a = 2 * q + 1 := ⟨a / 2, by omega⟩
      rcases ha_odd with ⟨q, rfl⟩
      have hmul : ((2 * q + 1) * (p + 1)) % 4 = 2 := by
        have h_exp : (2 * q + 1) * (p + 1) = q * (2 * (p + 1)) + (p + 1) := by
          rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm 2 q, Nat.mul_assoc]
        have h2p : (2 * (p + 1)) % 4 = 0 := by omega
        have hq_zero : (q * (2 * (p + 1))) % 4 = 0 := by
          rw [Nat.mul_mod, h2p, Nat.mul_zero]
        rw [h_exp, Nat.add_mod, hq_zero, Nat.zero_add, Nat.mod_mod, hpp]
      have hres : (1 + (2 * q + 1) * (p + 1)) % 4 = 3 := by
        rw [Nat.add_mod, hmul]
      simp [hp1, ha1, hres]
  · have hpp : (p + 1) % 4 = 0 := by omega
    have hmul : (a * (p + 1)) % 4 = 0 := by
      rw [Nat.mul_mod, hpp, Nat.mul_zero]
    have hres : (1 + a * (p + 1)) % 4 = 1 := by
      rw [Nat.add_mod, hmul]
    simp [hp3, hres]

theorem listProdSigma_mod_4 (l : List (Nat × Nat))
    (hall : ∀ pe ∈ l, IsPrime pe.1 ∧ pe.1 % 2 = 1 ∧ pe.2 % 2 = 0) :
    listProdSigma l % 4 =
      if (l.filter (fun pe => pe.1 % 4 == 1 && pe.2 % 4 == 2)).length % 2 = 1 then 3 else 1 := by
  induction l with
  | nil =>
    have hs : listProdSigma [] = 1 := by decide
    simp [hs]
  | cons pe xs ih =>
    have hpe := hall pe (by simp)
    have hxs := ih (fun z hz => hall z (by simp [hz]))
    rw [listProdSigma_cons, Nat.mul_mod]
    let a := pe.2 / 2
    have he2a : pe.2 = 2 * a := by omega
    have hsig : sigma (pe.1 ^ pe.2) % 4 = if pe.1 % 4 = 1 ∧ a % 2 = 1 then 3 else 1 := by
      rw [he2a]
      exact sigma_prime_pow_even_mod_4 hpe.1 hpe.2.1
    have ha_iff : (pe.1 % 4 = 1 ∧ a % 2 = 1) ↔ (pe.1 % 4 = 1 ∧ pe.2 % 4 = 2) := by
      omega
    rw [hsig, hxs]
    simp only [List.filter_cons]
    let xsF := xs.filter (fun pe => pe.1 % 4 == 1 && pe.2 % 4 == 2)
    change (if pe.1 % 4 = 1 ∧ a % 2 = 1 then 3 else 1) *
        (if xsF.length % 2 = 1 then 3 else 1) % 4 =
      if (if (pe.1 % 4 == 1 && pe.2 % 4 == 2) = true then pe :: xsF else xsF).length % 2 = 1
      then 3 else 1
    by_cases hcond : pe.1 % 4 = 1 ∧ pe.2 % 4 = 2
    · have hbool : (pe.1 % 4 == 1 && pe.2 % 4 == 2) = true := by
        simp [hcond.1, hcond.2]
      have ha_c : pe.1 % 4 = 1 ∧ a % 2 = 1 := ha_iff.mpr hcond
      have h_lhs1 : (if pe.1 % 4 = 1 ∧ a % 2 = 1 then 3 else 1) = 3 := by
        split
        · rfl
        · contradiction
      have h_rhs1 : (if (pe.1 % 4 == 1 && pe.2 % 4 == 2) = true then pe :: xsF else xsF) = pe :: xsF := by
        split
        · rfl
        · contradiction
      rw [h_lhs1, h_rhs1, List.length_cons]
      by_cases hpar : xsF.length % 2 = 1
      · have hpar2 : (xsF.length + 1) % 2 = 0 := by omega
        have hl : (if xsF.length % 2 = 1 then 3 else 1) = 3 := by
          split <;> first | rfl | contradiction
        have hr : (if (xsF.length + 1) % 2 = 1 then 3 else 1) = 1 := by
          split <;> first | omega | rfl
        rw [hl, hr]
      · have hpar2 : (xsF.length + 1) % 2 = 1 := by omega
        have hl : (if xsF.length % 2 = 1 then 3 else 1) = 1 := by
          split <;> first | contradiction | rfl
        have hr : (if (xsF.length + 1) % 2 = 1 then 3 else 1) = 3 := by
          split <;> first | rfl | contradiction
        rw [hl, hr]
    · have hbool : (pe.1 % 4 == 1 && pe.2 % 4 == 2) = false := by
        cases hb : (pe.1 % 4 == 1 && pe.2 % 4 == 2)
        · rfl
        · exfalso
          simp only [Bool.and_eq_true, beq_iff_eq] at hb
          exact hcond hb
      have hna : ¬ (pe.1 % 4 = 1 ∧ a % 2 = 1) := fun h => hcond (ha_iff.mp h)
      have h_lhs1 : (if pe.1 % 4 = 1 ∧ a % 2 = 1 then 3 else 1) = 1 := by
        split
        · contradiction
        · rfl
      have h_rhs1 : (if (pe.1 % 4 == 1 && pe.2 % 4 == 2) = true then pe :: xsF else xsF) = xsF := by
        split
        · rename_i ht; simp [ht] at hbool
        · rfl
      rw [h_lhs1, h_rhs1, Nat.one_mul]
      split
      · decide
      · decide

/-- Parity obstruction: in any friend of 10, the number of prime factors `p ≡ 1 (mod 4)`
    whose exponent satisfies `v_p(N) ≡ 2 (mod 4)` (odd half-exponent) is EVEN. -/
theorem friend_even_count_one_mod_four_odd_half {N : Nat} (hN : IsFriendOf10 N) :
    ((factorList N).filter (fun pe => pe.1 % 4 == 1 && pe.2 % 4 == 2)).length % 2 = 0 := by
  have hprops := factorList_props N hN.1
  have hall : ∀ pe ∈ factorList N, IsPrime pe.1 ∧ pe.1 % 2 = 1 ∧ pe.2 % 2 = 0 := by
    intro pe hmem
    have hpe := hprops.2.2.1 pe hmem
    have heven := friend_factor_even hN hmem
    have hpdvd : pe.1 ∣ N := Nat.dvd_trans (dvd_self_pow_pos hpe.2.1) hpe.2.2.1
    have hp_odd : pe.1 % 2 = 1 := by
      have hne2 := friend_odd hN
      by_cases h2 : pe.1 % 2 = 0
      · exfalso; exact hne2 (Nat.dvd_trans (Nat.dvd_of_mod_eq_zero h2) hpdvd)
      · omega
    exact ⟨hpe.1, hp_odd, heven.1⟩
  have hl4 := listProdSigma_mod_4 (factorList N) hall
  rw [hprops.2.1] at hl4
  have hs8 := friend_sigma_mod_8 hN
  have hs4 : sigma N % 4 = 1 := by omega
  rw [hs4] at hl4
  split at hl4
  · omega
  · rename_i hne
    omega

theorem nodup_of_pairwise_fst_lt {l : List (Nat × Nat)}
    (h : l.Pairwise (fun a b => a.1 < b.1)) : l.Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons x xs ih =>
    have hc := List.pairwise_cons.mp h
    rw [List.nodup_cons]
    refine ⟨?_, ih hc.2⟩
    intro hmem
    have := hc.1 x hmem
    omega

theorem nodup_filter_pairs (p : Nat × Nat → Bool) {l : List (Nat × Nat)} (h : l.Nodup) :
    (l.filter p).Nodup := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    have hc := List.nodup_cons.mp h
    simp only [List.filter_cons]
    cases hpx : p x
    · exact ih hc.2
    · dsimp
      rw [List.nodup_cons]
      refine ⟨?_, ih hc.2⟩
      intro hmem
      exact hc.1 (List.mem_filter.mp hmem).1

/-- Partner Theorem: if `v_5(N) ≡ 2 (mod 4)` (in particular `5^2 ‖ N`), any friend of 10
    must possess at least one other prime factor `p ≠ 5` with `p ≡ 1 (mod 4)` and `v_p(N) ≡ 2 (mod 4)`. -/
theorem friend_five_partner_mod_4 {N : Nat} (hN : IsFriendOf10 N) (h5 : vp 5 N % 4 = 2) :
    ∃ p e, IsPrime p ∧ p ≠ 5 ∧ (p, e) ∈ factorList N ∧ p % 4 = 1 ∧ e % 4 = 2 := by
  have hprops := factorList_props N hN.1
  have h5_dvd : 5 ∣ N := friend_div_five hN
  have h5_mem := hprops.2.2.2.2 5 prime_five h5_dvd
  let L := (factorList N).filter (fun pe => pe.1 % 4 == 1 && pe.2 % 4 == 2)
  have h5_in_L : (5, vp 5 N) ∈ L := by
    apply List.mem_filter.mpr
    refine ⟨h5_mem, ?_⟩
    simp [h5]
  have hL_nodup : L.Nodup := nodup_filter_pairs _ (nodup_of_pairwise_fst_lt hprops.2.2.2.1)
  have hL_even : L.length % 2 = 0 := friend_even_count_one_mod_four_odd_half hN
  have hL_ge2 : L.length ≥ 2 := by
    cases hL : L with
    | nil => rw [hL] at h5_in_L; cases h5_in_L
    | cons a rest =>
      cases rest with
      | nil =>
        rw [hL] at hL_even
        simp at hL_even
      | cons b rest2 =>
        simp
  have hex : ∃ pe ∈ L, pe ≠ (5, vp 5 N) := by
    cases hL : L with
    | nil => rw [hL] at hL_ge2; simp at hL_ge2
    | cons a rest =>
      cases rest with
      | nil => rw [hL] at hL_ge2; simp at hL_ge2
      | cons b rest2 =>
        by_cases ha : a = (5, vp 5 N)
        · have hnd := List.nodup_cons.mp (hL ▸ hL_nodup)
          have hba : b ≠ (5, vp 5 N) := by
            intro hbeq
            apply hnd.1
            rw [ha, ← hbeq]
            exact List.mem_cons_self
          exact ⟨b, List.mem_cons_of_mem _ List.mem_cons_self, hba⟩
        · exact ⟨a, List.mem_cons_self, ha⟩
  rcases hex with ⟨⟨p, e⟩, hmem_L, hne⟩
  rw [List.mem_filter] at hmem_L
  rcases hmem_L with ⟨hmem_fl, hpred⟩
  simp only [Bool.and_eq_true, beq_iff_eq] at hpred
  have hpe := hprops.2.2.1 (p, e) hmem_fl
  dsimp at hpe
  have hp_ne5 : p ≠ 5 := by
    intro hp5
    subst hp5
    have he_eq : e = vp 5 N := hpe.2.2.2
    subst he_eq
    exact hne rfl
  exact ⟨p, e, hpe.1, hp_ne5, hmem_fl, hpred.1, hpred.2⟩

/-- Elementary Mod-4 Parity Exclusion: for all `ω(N) ∈ Nat`, no number
    with `v_5(N) ≡ 2 (mod 4)` and all other prime divisors `≡ 3 (mod 4)` can be a friend of 10
    (since `σ(N) ≡ 3 ≠ 1 (mod 4)`). -/
theorem friend_impossible_all_3mod4_when_a5_odd {N : Nat} (hN : IsFriendOf10 N)
    (h5 : vp 5 N % 4 = 2)
    (hall : ∀ p, IsPrime p → p ∣ N → p ≠ 5 → p % 4 = 3) : False := by
  rcases friend_five_partner_mod_4 hN h5 with ⟨p, e, hp, hp5, hmem, hp1, _⟩
  have hprops := factorList_props N hN.1
  have hpe := hprops.2.2.1 (p, e) hmem
  have hp_dvd : p ∣ N := Nat.dvd_trans (dvd_self_pow_pos hpe.2.1) hpe.2.2.1
  have hp3 := hall p hp hp_dvd hp5
  omega

/-- Largest-Prime Smoothness Theorem: if `P` is the largest prime dividing a friend of 10 `N`,
    then every prime factor `q ≠ 3` of `σ(P ^ v_P(N))` satisfies `q < P` and `q ∣ N`. -/
theorem friend_max_prime_sigma_smooth {N P q : Nat} (hN : IsFriendOf10 N)
    (hP : IsPrime P) (hPN : P ∣ N) (hmax : ∀ r, IsPrime r → r ∣ N → r ≤ P)
    (hq : IsPrime q) (hq_sig : q ∣ sigma (P ^ vp P N)) (hq3 : q ≠ 3) :
    q < P ∧ q ∣ N := by
  have hvp := vp_pow_dvd P N hP.1 hN.1
  let e := vp P N
  let m := N / P ^ e
  have hmul : P ^ e * m = N := Nat.mul_div_cancel' hvp.1
  have hcop_Pm : Nat.gcd P m = 1 := by
    rcases hP.2 _ (Nat.gcd_dvd_left P m) with h1 | hPeq
    · exact h1
    · exfalso
      apply hvp.2
      change P ∣ m
      calc P = Nat.gcd P m := hPeq.symm
        _ ∣ m := Nat.gcd_dvd_right P m
  have hcop_Pem : Nat.gcd (P ^ e) m = 1 := Nat.Coprime.pow_left e hcop_Pm
  have hsig_dvd : sigma (P ^ e) ∣ sigma N :=
    ⟨sigma m, by rw [← hmul, sigma_mul_coprime (P ^ e) m hcop_Pem]⟩
  have hq_9N : q ∣ 9 * N :=
    Nat.dvd_trans (Nat.dvd_trans hq_sig hsig_dvd) ⟨5, by rw [Nat.mul_comm (sigma N) 5]; exact hN.2.2.symm⟩
  have hcop_q3 : Nat.Coprime q 3 := by
    have hg : Nat.gcd q 3 ∣ 3 := Nat.gcd_dvd_right q 3
    rcases prime_three.2 _ hg with h1 | h3eq
    · exact h1
    · exfalso
      have h3q : 3 ∣ q := by
        calc 3 = Nat.gcd q 3 := h3eq.symm
          _ ∣ q := Nat.gcd_dvd_left q 3
      rcases hq.2 3 h3q with h1 | hqeq
      · omega
      · exact hq3 hqeq.symm
  have hcop_q9 : Nat.Coprime q 9 := by
    have h9_eq : (9 : Nat) = 3 * 3 := by decide
    rw [h9_eq]
    exact Nat.Coprime.mul_right hcop_q3 hcop_q3
  have hq_N : q ∣ N := Nat.Coprime.dvd_of_dvd_mul_left hcop_q9 hq_9N
  have hq_le_P : q ≤ P := hmax q hq hq_N
  have hq_ne_P : q ≠ P := by
    intro hqP
    subst hqP
    have hmul_s := sigma_prime_pow_mul_sub q e hq
    have hq_pow : q ∣ q ^ (e + 1) := dvd_self_pow_pos (by omega)
    rcases hq_sig with ⟨t, ht⟩
    change sigma (q ^ e) = q * t at ht
    rcases hq_pow with ⟨u, hu⟩
    have h1 : (q - 1) * (q * t) + 1 = q * u := by rw [ht, hu] at hmul_s; exact hmul_s
    have hq_dvd1 : q ∣ 1 := by
      refine ⟨u - (q - 1) * t, ?_⟩
      have hmul_eq : (q - 1) * (q * t) = q * ((q - 1) * t) := by
        rw [← Nat.mul_assoc, Nat.mul_comm (q - 1) q, Nat.mul_assoc]
      rw [hmul_eq] at h1
      have hle : (q - 1) * t ≤ u := by
        by_cases hgt : u < (q - 1) * t
        · have : q * u < q * ((q - 1) * t) := Nat.mul_lt_mul_of_pos_left hgt (by have := hq.1; omega)
          omega
        · omega
      rw [Nat.mul_sub]
      omega
    have := Nat.eq_one_of_dvd_one hq_dvd1
    have := hq.1
    omega
  exact ⟨Nat.lt_of_le_of_ne hq_le_P hq_ne_P, hq_N⟩

def listProdExcess (l : List (Nat × Nat)) : Nat :=
  l.foldl (fun acc pe => acc * pe.1 ^ (pe.2 - 2)) 1

theorem listProdExcess_cons (pe : Nat × Nat) (l : List (Nat × Nat)) :
    listProdExcess (pe :: l) = pe.1 ^ (pe.2 - 2) * listProdExcess l := by
  unfold listProdExcess
  simp only [List.foldl_cons, Nat.one_mul]
  exact foldl_mul_init (fun x => x.1 ^ (x.2 - 2)) l (pe.1 ^ (pe.2 - 2))

theorem listProdPow_eq_sq_mul_excess (l : List (Nat × Nat)) (hall : ∀ pe ∈ l, pe.2 ≥ 2) :
    listProdPow l = (listProdP l * listProdP l) * listProdExcess l := by
  induction l with
  | nil => decide
  | cons pe xs ih =>
    have hpe := hall pe (by simp)
    have hxs := ih (fun z hz => hall z (by simp [hz]))
    rw [listProdPow_cons, listProdP_cons, listProdExcess_cons, hxs]
    have hpow : pe.1 ^ pe.2 = (pe.1 * pe.1) * pe.1 ^ (pe.2 - 2) := by
      have he : pe.2 = 2 + (pe.2 - 2) := by omega
      conv => lhs; rw [he]
      rw [Nat.pow_add, Nat.pow_two]
    rw [hpow]
    calc ((pe.1 * pe.1) * pe.1 ^ (pe.2 - 2)) * ((listProdP xs * listProdP xs) * listProdExcess xs)
        = (pe.1 * pe.1) * (pe.1 ^ (pe.2 - 2) * ((listProdP xs * listProdP xs) * listProdExcess xs)) :=
          Nat.mul_assoc _ _ _
      _ = (pe.1 * pe.1) * ((listProdP xs * listProdP xs) * (pe.1 ^ (pe.2 - 2) * listProdExcess xs)) := by
          rw [Nat.mul_left_comm (pe.1 ^ (pe.2 - 2)) (listProdP xs * listProdP xs) (listProdExcess xs)]
      _ = ((pe.1 * pe.1) * (listProdP xs * listProdP xs)) * (pe.1 ^ (pe.2 - 2) * listProdExcess xs) :=
          (Nat.mul_assoc _ _ _).symm
      _ = ((pe.1 * listProdP xs) * (pe.1 * listProdP xs)) * (pe.1 ^ (pe.2 - 2) * listProdExcess xs) := by
          congr 1
          simp only [Nat.mul_assoc, Nat.mul_left_comm]

/-- Unconditional Lean lower bound combining `friend_omega_ge_6`, `friend_has_prime_ge_31`,
    and `friend_has_fourth_power` (`∃ p ≥ 11, p^4 ∣ N`):
    `N ≥ 11^2 * (5 * 7 * 11 * 13 * 17 * 31)^2 = 841811325580225` (≈ `8.42 × 10^14`,
    elementary compared to Fifka's Nov 2026 computational bound `N > 10^38`). -/
theorem friend_ge_improved_bound {N : Nat} (hN : IsFriendOf10 N) :
    N ≥ 841811325580225 := by
  have hprops := factorList_props N hN.1
  have hlen := friend_omega_ge_6 hN
  have hpw := hprops.2.2.2.1
  rcases friend_has_prime_ge_31 hN with ⟨q, hq, hqN, hq31⟩
  have hq_mem := hprops.2.2.2.2 q hq hqN
  rcases friend_has_fourth_power hN with ⟨r, hr, hr11, hr4⟩
  have hr_dvd : r ∣ N := Nat.dvd_trans (dvd_self_pow_pos (by decide : 4 ≥ 1)) hr4
  have hr_mem := hprops.2.2.2.2 r hr hr_dvd
  have hall_p : ∀ pe ∈ factorList N, IsPrime pe.1 ∧ pe.1 ≥ 5 ∧ pe.2 ≥ 2 := by
    intro pe hmem
    have hs := hprops.2.2.1 pe hmem
    have hdvd : pe.1 ∣ N := Nat.dvd_trans (dvd_self_pow_pos hs.2.1) hs.2.2.1
    exact ⟨hs.1, friend_least_prime_five hN hs.1 hdvd, (friend_factor_even hN hmem).2⟩
  have hP_ge1 : ∀ xs : List (Nat × Nat), (∀ pe ∈ xs, IsPrime pe.1 ∧ pe.1 ≥ 5 ∧ pe.2 ≥ 2) →
      listProdP xs ≥ 1 := by
    intro xs hxs
    induction xs with
    | nil => decide
    | cons y ys ihy =>
      rw [listProdP_cons]
      have hy := (hxs y (by simp)).2.1
      exact Nat.mul_pos (by omega) (ihy (fun z hz => hxs z (by simp [hz])))
  have hEx_ge1 : ∀ xs : List (Nat × Nat), (∀ pe ∈ xs, IsPrime pe.1 ∧ pe.1 ≥ 5 ∧ pe.2 ≥ 2) →
      listProdExcess xs ≥ 1 := by
    intro xs hxs
    induction xs with
    | nil => decide
    | cons y ys ihy =>
      rw [listProdExcess_cons]
      have hy := (hxs y (by simp)).2.1
      exact Nat.mul_pos (Nat.pow_pos (by omega)) (ihy (fun z hz => hxs z (by simp [hz])))
  have hEx_mem : ∀ xs : List (Nat × Nat), (∀ pe ∈ xs, IsPrime pe.1 ∧ pe.1 ≥ 5 ∧ pe.2 ≥ 2) →
      ∀ pe ∈ xs, pe.1 ^ (pe.2 - 2) ≤ listProdExcess xs := by
    intro xs hxs pe hmem
    induction xs with
    | nil => cases hmem
    | cons y ys ihy =>
      rw [listProdExcess_cons]
      rcases List.mem_cons.mp hmem with rfl | hys
      · have h1 := hEx_ge1 ys (fun z hz => hxs z (by simp [hz]))
        calc pe.1 ^ (pe.2 - 2) = pe.1 ^ (pe.2 - 2) * 1 := (Nat.mul_one _).symm
          _ ≤ pe.1 ^ (pe.2 - 2) * listProdExcess ys := Nat.mul_le_mul_left _ h1
      · have hy := (hxs y (by simp)).2.1
        have hy_pos : y.1 ^ (y.2 - 2) ≥ 1 := Nat.pow_pos (by omega)
        calc pe.1 ^ (pe.2 - 2) ≤ listProdExcess ys := ihy (fun z hz => hxs z (by simp [hz])) hys
          _ = 1 * listProdExcess ys := (Nat.one_mul _).symm
          _ ≤ y.1 ^ (y.2 - 2) * listProdExcess ys := Nat.mul_le_mul_right _ hy_pos
  have hr_vp4 : vp r N ≥ 4 := by
    have hvp := vp_pow_dvd r N hr.1 hN.1
    by_cases hlt : vp r N < 4
    · exfalso
      have hr4_dvd_vp : r ^ 4 ∣ r ^ vp r N → False := by
        intro h
        exact absurd (Nat.pow_le_pow_iff_right hr.1 |>.mp (Nat.le_of_dvd (Nat.pow_pos (by omega)) h)) (by omega)
      -- Simpler: if vp r N ≤ 3, r^4 ∣ N implies r ∣ N / r^(vp r N)
      have hr_pow : r ^ (vp r N + 1) ∣ r ^ 4 := Nat.pow_dvd_pow r (by omega)
      have hr_n : r ^ (vp r N + 1) ∣ N := Nat.dvd_trans hr_pow hr4
      rcases hr_n with ⟨t, ht⟩
      have hpos : r ^ vp r N > 0 := Nat.pow_pos (by omega)
      have hdiv : N / r ^ vp r N = r * t := by
        conv => lhs; arg 1; rw [ht]
        rw [Nat.pow_succ, Nat.mul_assoc]
        exact Nat.mul_div_cancel_left (r * t) hpos
      exact hvp.2 ⟨t, hdiv⟩
    · omega
  have hEx_bound : listProdExcess (factorList N) ≥ 121 := by
    have hm := hEx_mem (factorList N) hall_p (r, vp r N) hr_mem
    dsimp at hm
    have hex_ge : 121 ≤ r ^ (vp r N - 2) := by
      have h121 : (121 : Nat) = 11 ^ 2 := by decide
      rw [h121]
      calc 11 ^ 2 ≤ r ^ 2 := Nat.pow_le_pow_left hr11 2
        _ ≤ r ^ (vp r N - 2) := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  have hP_bound : listProdP (factorList N) ≥ 2637635 := by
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
                have hP_tail : x6.1 * listProdP l6 ≥ 31 := by
                  by_cases hq_l6 : (q, vp q N) ∈ l6
                  · have hmem_p_le : ∀ xs : List (Nat × Nat),
                        (∀ pe ∈ xs, IsPrime pe.1 ∧ pe.1 ≥ 5 ∧ pe.2 ≥ 2) →
                        ∀ pe ∈ xs, pe.1 ≤ listProdP xs := by
                      intro xs hxs pe hmem
                      induction xs with
                      | nil => cases hmem
                      | cons y ys ihy =>
                        rw [listProdP_cons]
                        rcases List.mem_cons.mp hmem with rfl | hys
                        · have h1 := hP_ge1 ys (fun z hz => hxs z (by simp [hz]))
                          calc pe.1 = pe.1 * 1 := (Nat.mul_one _).symm
                            _ ≤ pe.1 * listProdP ys := Nat.mul_le_mul_left _ h1
                        · have hy := (hxs y (by simp)).2.1
                          calc pe.1 ≤ listProdP ys := ihy (fun z hz => hxs z (by simp [hz])) hys
                            _ = 1 * listProdP ys := (Nat.one_mul _).symm
                            _ ≤ y.1 * listProdP ys := Nat.mul_le_mul_right _ (by omega)
                    have hl6_ge := hmem_p_le l6 (fun z hz => hall_p z (by simp [hz])) (q, vp q N) hq_l6
                    calc 31 ≤ q := hq31
                      _ ≤ listProdP l6 := hl6_ge
                      _ = 1 * listProdP l6 := (Nat.one_mul _).symm
                      _ ≤ x6.1 * listProdP l6 := Nat.mul_le_mul_right _ (by have := hx6.2.1; omega)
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
                    have hl6_ge1 := hP_ge1 l6 (fun z hz => hall_p z (by simp [hz]))
                    calc 31 ≤ x6.1 := hx6_ge31
                      _ = x6.1 * 1 := (Nat.mul_one _).symm
                      _ ≤ x6.1 * listProdP l6 := Nat.mul_le_mul_left _ hl6_ge1
                rw [listProdP_cons, listProdP_cons, listProdP_cons, listProdP_cons, listProdP_cons, listProdP_cons]
                have hm := Nat.mul_le_mul hx1.2.1 (Nat.mul_le_mul hx2_ge7 (Nat.mul_le_mul hx3_ge11 (Nat.mul_le_mul hx4_ge13 (Nat.mul_le_mul hx5_ge17 hP_tail))))
                have heval : 5 * (7 * (11 * (13 * (17 * 31)))) = 2637635 := by decide
                omega
  have hN_eq : N = (listProdP (factorList N) * listProdP (factorList N)) * listProdExcess (factorList N) := by
    conv => lhs; rw [← hprops.1]
    exact listProdPow_eq_sq_mul_excess (factorList N) (fun pe h => (hall_p pe h).2.2)
  have hsq : 2637635 * 2637635 ≤ listProdP (factorList N) * listProdP (factorList N) :=
    Nat.mul_le_mul hP_bound hP_bound
  have hfinal := Nat.mul_le_mul hsq hEx_bound
  have heval : (2637635 * 2637635) * 121 = 841811325580225 := by decide
  omega

end Solitary10
