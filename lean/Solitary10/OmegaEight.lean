import Solitary10.Certificate
import Solitary10.CertOmega6
import Solitary10.CertOmega7
import Solitary10.Advanced

namespace Solitary10

/-- Any friend of 10 cannot have exactly 6 distinct prime divisors (via Lean-verified certificate). -/
theorem friend_omega_ne_6 {N : Nat} (hN : IsFriendOf10 N) :
    (factorList N).length ≠ 6 := by
  intro hk
  have hb := friend_e5_bound_of_omega hN
  rw [hk] at hb
  have he5 : vp 5 N = 2 ∨ vp 5 N = 4 ∨ vp 5 N = 6 ∨ vp 5 N = 8 ∨ vp 5 N = 10 ∨
      vp 5 N = 12 ∨ vp 5 N = 14 ∨ vp 5 N = 16 ∨ vp 5 N = 18 ∨ vp 5 N = 20 := by omega
  have hs := rootStateValid hN hk
  rcases he5 with h | h | h | h | h | h | h | h | h | h <;> rw [h] at hs
  · exact checkCert_sound hN certOmega6_e2 (rootState 6 2) hs check_omega6_e2
  · exact checkCert_sound hN certOmega6_e4 (rootState 6 4) hs check_omega6_e4
  · exact checkCert_sound hN certOmega6_e6 (rootState 6 6) hs check_omega6_e6
  · exact checkCert_sound hN certOmega6_e8 (rootState 6 8) hs check_omega6_e8
  · exact checkCert_sound hN certOmega6_e10 (rootState 6 10) hs check_omega6_e10
  · exact checkCert_sound hN certOmega6_e12 (rootState 6 12) hs check_omega6_e12
  · exact checkCert_sound hN certOmega6_e14 (rootState 6 14) hs check_omega6_e14
  · exact checkCert_sound hN certOmega6_e16 (rootState 6 16) hs check_omega6_e16
  · exact checkCert_sound hN certOmega6_e18 (rootState 6 18) hs check_omega6_e18
  · exact checkCert_sound hN certOmega6_e20 (rootState 6 20) hs check_omega6_e20

/-- Any friend of 10 cannot have exactly 7 distinct prime divisors (via Lean-verified certificate). -/
theorem friend_omega_ne_7 {N : Nat} (hN : IsFriendOf10 N) :
    (factorList N).length ≠ 7 := by
  intro hk
  have hb := friend_e5_bound_of_omega hN
  rw [hk] at hb
  have he5 : vp 5 N = 2 ∨ vp 5 N = 4 ∨ vp 5 N = 6 ∨ vp 5 N = 8 ∨ vp 5 N = 10 ∨
      vp 5 N = 12 ∨ vp 5 N = 14 ∨ vp 5 N = 16 ∨ vp 5 N = 18 ∨ vp 5 N = 20 ∨
      vp 5 N = 22 ∨ vp 5 N = 24 ∨ vp 5 N = 26 ∨ vp 5 N = 28 ∨ vp 5 N = 30 := by omega
  have hs := rootStateValid hN hk
  rcases he5 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> rw [h] at hs
  · exact checkCert_sound hN certOmega7_e2 (rootState 7 2) hs check_omega7_e2
  · exact checkCert_sound hN certOmega7_e4 (rootState 7 4) hs check_omega7_e4
  · exact checkCert_sound hN certOmega7_e6 (rootState 7 6) hs check_omega7_e6
  · exact checkCert_sound hN certOmega7_e8 (rootState 7 8) hs check_omega7_e8
  · exact checkCert_sound hN certOmega7_e10 (rootState 7 10) hs check_omega7_e10
  · exact checkCert_sound hN certOmega7_e12 (rootState 7 12) hs check_omega7_e12
  · exact checkCert_sound hN certOmega7_e14 (rootState 7 14) hs check_omega7_e14
  · exact checkCert_sound hN certOmega7_e16 (rootState 7 16) hs check_omega7_e16
  · exact checkCert_sound hN certOmega7_e18 (rootState 7 18) hs check_omega7_e18
  · exact checkCert_sound hN certOmega7_e20 (rootState 7 20) hs check_omega7_e20
  · exact checkCert_sound hN certOmega7_e22 (rootState 7 22) hs check_omega7_e22
  · exact checkCert_sound hN certOmega7_e24 (rootState 7 24) hs check_omega7_e24
  · exact checkCert_sound hN certOmega7_e26 (rootState 7 26) hs check_omega7_e26
  · exact checkCert_sound hN certOmega7_e28 (rootState 7 28) hs check_omega7_e28
  · exact checkCert_sound hN certOmega7_e30 (rootState 7 30) hs check_omega7_e30

/-- Main Pillar A theorem: every friend of 10 has at least 8 distinct prime divisors. -/
theorem friend_omega_ge_8 {N : Nat} (hN : IsFriendOf10 N) :
    (factorList N).length ≥ 8 := by
  have h6 := friend_omega_ge_6 hN
  have hne6 := friend_omega_ne_6 hN
  have hne7 := friend_omega_ne_7 hN
  omega

private theorem next_prime_ge_17_19 {a b : Nat} (hb : IsPrime b) (hlt : a < b) :
    (a ≥ 17 → b ≥ 19) ∧ (a ≥ 19 → b ≥ 23) := by
  refine ⟨?_, ?_⟩
  · intro ha17
    have hb18 : b ≠ 18 := fun h => by subst h; rcases hb.2 2 ⟨9, rfl⟩ with h | h <;> omega
    omega
  · intro ha19
    have hb20 : b ≠ 20 := fun h => by subst h; rcases hb.2 2 ⟨10, rfl⟩ with h | h <;> omega
    have hb21 : b ≠ 21 := fun h => by subst h; rcases hb.2 3 ⟨7, rfl⟩ with h | h <;> omega
    have hb22 : b ≠ 22 := fun h => by subst h; rcases hb.2 2 ⟨11, rfl⟩ with h | h <;> omega
    omega

/-- Unconditional Lean lower bound derived from `friend_omega_ge_8`,
    `friend_has_prime_ge_31`, and `friend_has_fourth_power` (`∃ r ≥ 11, r^4 ∣ N`):
    `N ≥ 11^2 * (5 * 7 * 11 * 13 * 17 * 19 * 23 * 31)^2 = 160759867034729988025` (`≈ 1.608 × 10^20`). -/
theorem friend_ge_omega8_bound {N : Nat} (hN : IsFriendOf10 N) :
    N ≥ 160759867034729988025 := by
  have hprops := factorList_props N hN.1
  have hlen := friend_omega_ge_8 hN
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
  have hP_bound : listProdP (factorList N) ≥ 1152646495 := by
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
              | cons x6 l6 => cases l6 with
                | nil => rw [hfl] at hlen; simp at hlen
                | cons x7 l7 => cases l7 with
                  | nil => rw [hfl] at hlen; simp at hlen
                  | cons x8 l8 =>
                    rw [hfl] at hpw hall_p hq_mem
                    have hpw1 := List.pairwise_cons.mp hpw
                    have hpw2 := List.pairwise_cons.mp hpw1.2
                    have hpw3 := List.pairwise_cons.mp hpw2.2
                    have hpw4 := List.pairwise_cons.mp hpw3.2
                    have hpw5 := List.pairwise_cons.mp hpw4.2
                    have hpw6 := List.pairwise_cons.mp hpw5.2
                    have hpw7 := List.pairwise_cons.mp hpw6.2
                    have hx1 := hall_p x1 (by simp)
                    have hx2 := hall_p x2 (by simp)
                    have hx3 := hall_p x3 (by simp)
                    have hx4 := hall_p x4 (by simp)
                    have hx5 := hall_p x5 (by simp)
                    have hx6 := hall_p x6 (by simp)
                    have hx7 := hall_p x7 (by simp)
                    have hx8 := hall_p x8 (by simp)
                    have hx2_ge7 := (next_prime_step hx2.1 hx1.2.1 (hpw1.1 x2 (by simp))).1 rfl
                    have hx3_ge11 := (next_prime_step hx3.1 hx2_ge7 (hpw2.1 x3 (by simp))).2.1 rfl
                    have hx4_ge13 := (next_prime_step hx4.1 hx3_ge11 (hpw3.1 x4 (by simp))).2.2.1 rfl
                    have hx5_ge17 := (next_prime_step hx5.1 hx4_ge13 (hpw4.1 x5 (by simp))).2.2.2 rfl
                    have hx6_ge19 := (next_prime_ge_17_19 hx6.1 (hpw5.1 x6 (by simp))).1 hx5_ge17
                    have hx7_ge23 := (next_prime_ge_17_19 hx7.1 (hpw6.1 x7 (by simp))).2 hx6_ge19
                    have hP_tail : x8.1 * listProdP l8 ≥ 31 := by
                      by_cases hq_l8 : (q, vp q N) ∈ l8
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
                        have hl8_ge := hmem_p_le l8 (fun z hz => hall_p z (by simp [hz])) (q, vp q N) hq_l8
                        calc 31 ≤ q := hq31
                          _ ≤ listProdP l8 := hl8_ge
                          _ = 1 * listProdP l8 := (Nat.one_mul _).symm
                          _ ≤ x8.1 * listProdP l8 := Nat.mul_le_mul_right _ (by have := hx8.2.1; omega)
                      · have hx8_ge31 : x8.1 ≥ 31 := by
                          rcases List.mem_cons.mp hq_mem with rfl | h1
                          · have := hpw1.1 x8 (by simp); omega
                          · rcases List.mem_cons.mp h1 with rfl | h2
                            · have := hpw2.1 x8 (by simp); omega
                            · rcases List.mem_cons.mp h2 with rfl | h3
                              · have := hpw3.1 x8 (by simp); omega
                              · rcases List.mem_cons.mp h3 with rfl | h4
                                · have := hpw4.1 x8 (by simp); omega
                                · rcases List.mem_cons.mp h4 with rfl | h5
                                  · have := hpw5.1 x8 (by simp); omega
                                  · rcases List.mem_cons.mp h5 with rfl | h6
                                    · have := hpw6.1 x8 (by simp); omega
                                    · rcases List.mem_cons.mp h6 with rfl | h7
                                      · have := hpw7.1 x8 (by simp); omega
                                      · rcases List.mem_cons.mp h7 with rfl | h8
                                        · exact hq31
                                        · contradiction
                        have hl8_ge1 := hP_ge1 l8 (fun z hz => hall_p z (by simp [hz]))
                        calc 31 ≤ x8.1 := hx8_ge31
                          _ = x8.1 * 1 := (Nat.mul_one _).symm
                          _ ≤ x8.1 * listProdP l8 := Nat.mul_le_mul_left _ hl8_ge1
                    rw [listProdP_cons, listProdP_cons, listProdP_cons, listProdP_cons,
                      listProdP_cons, listProdP_cons, listProdP_cons, listProdP_cons]
                    have hm := Nat.mul_le_mul hx1.2.1 (Nat.mul_le_mul hx2_ge7 (Nat.mul_le_mul hx3_ge11
                      (Nat.mul_le_mul hx4_ge13 (Nat.mul_le_mul hx5_ge17 (Nat.mul_le_mul hx6_ge19
                        (Nat.mul_le_mul hx7_ge23 hP_tail))))))
                    have heval : 5 * (7 * (11 * (13 * (17 * (19 * (23 * 31)))))) = 1152646495 := by decide
                    omega
  have hN_eq : N = (listProdP (factorList N) * listProdP (factorList N)) * listProdExcess (factorList N) := by
    conv => lhs; rw [← hprops.1]
    exact listProdPow_eq_sq_mul_excess (factorList N) (fun pe h => (hall_p pe h).2.2)
  have hsq : 1152646495 * 1152646495 ≤ listProdP (factorList N) * listProdP (factorList N) :=
    Nat.mul_le_mul hP_bound hP_bound
  have hfinal := Nat.mul_le_mul hsq hEx_bound
  have heval : (1152646495 * 1152646495) * 121 = 160759867034729988025 := by decide
  omega

end Solitary10
