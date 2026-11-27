import Solitary10.Sigma

namespace Solitary10

/-- A positive integer `N ≠ 10` is a friend of `10` iff `5 * σ(N) = 9 * N`. -/
def IsFriendOf10 (N : Nat) : Prop :=
  N > 0 ∧ N ≠ 10 ∧ 5 * sigma N = 9 * N

/-- The open conjecture: 10 is a solitary number (has no friends). -/
def Solitary10Conjecture : Prop :=
  ∀ N : Nat, ¬ IsFriendOf10 N

theorem prime_two : IsPrime 2 := isPrime_of_isPrimeBool (by decide)
theorem prime_three : IsPrime 3 := isPrime_of_isPrimeBool (by decide)
theorem prime_five : IsPrime 5 := isPrime_of_isPrimeBool (by decide)
theorem prime_thirteen : IsPrime 13 := isPrime_of_isPrimeBool (by decide)

/-- Euclid's lemma for our `IsPrime` predicate. -/
theorem IsPrime.dvd_mul {p a b : Nat} (hp : IsPrime p) (hdvd : p ∣ a * b) :
    p ∣ a ∨ p ∣ b := by
  by_cases hpa : p ∣ a
  · exact Or.inl hpa
  · have hcop : Nat.gcd p a = 1 := by
      rcases hp.2 _ (Nat.gcd_dvd_left p a) with h1 | hpeq
      · exact h1
      · exfalso; apply hpa; rw [← hpeq]; exact Nat.gcd_dvd_right p a
    exact Or.inr (Nat.Coprime.dvd_of_dvd_mul_left hcop hdvd)

theorem IsPrime.dvd_of_dvd_sq {p m : Nat} (hp : IsPrime p) (h : p ∣ m * m) : p ∣ m := by
  rcases hp.dvd_mul h with h1 | h2
  · exact h1
  · exact h2

/-- Any friend of 10 is divisible by 5. -/
theorem friend_div_five {N : Nat} (hN : IsFriendOf10 N) : 5 ∣ N := by
  have h5 : 5 ∣ 9 * N := ⟨sigma N, by rw [← hN.2.2]⟩
  have hcop : Nat.Coprime 5 9 := by decide
  exact Nat.Coprime.dvd_of_dvd_mul_left hcop h5

/-- Any friend of 10 is odd. -/
theorem friend_odd {N : Nat} (hN : IsFriendOf10 N) : ¬ (2 ∣ N) := by
  intro h2
  have h5 : 5 ∣ N := friend_div_five hN
  have hcop : Nat.Coprime 2 5 := by decide
  have h10 : 10 ∣ N := Nat.Coprime.mul_dvd_of_dvd_of_dvd hcop h2 h5
  rcases h10 with ⟨k, rfl⟩
  have hk_pos : k > 0 := by
    have := hN.1
    omega
  have hk_gt1 : k > 1 := by
    have hne := hN.2.1
    omega
  have hgt := sigma_mul_gt 10 k (by omega) hk_gt1
  rw [sigma_10] at hgt
  have heq := hN.2.2
  omega

/-- Any friend of 10 is an odd perfect square. -/
theorem friend_is_square {N : Nat} (hN : IsFriendOf10 N) : ∃ m, N = m * m := by
  have hodd_dvd : ¬ (2 ∣ N) := friend_odd hN
  have hodd_N : N % 2 = 1 := by
    have hmod : N % 2 ≠ 0 := fun h0 => hodd_dvd (Nat.dvd_of_mod_eq_zero h0)
    omega
  have hodd_s : sigma N % 2 = 1 := by
    have heq := hN.2.2
    have hmod : (5 * sigma N) % 2 = (9 * N) % 2 := congrArg (· % 2) heq
    rw [Nat.mul_mod, Nat.mul_mod 9 N 2, hodd_N] at hmod
    rcases Nat.mod_two_eq_zero_or_one (sigma N) with hs0 | hs1
    · simp [hs0] at hmod
    · exact hs1
  exact sigma_odd_imp_square N hN.1 hodd_N hodd_s

/-- Any friend of 10 is divisible by 25. -/
theorem friend_div_25 {N : Nat} (hN : IsFriendOf10 N) : 25 ∣ N := by
  rcases friend_is_square hN with ⟨m, rfl⟩
  have h5m : 5 ∣ m := prime_five.dvd_of_dvd_sq (friend_div_five hN)
  rcases h5m with ⟨k, rfl⟩
  refine ⟨k * k, ?_⟩
  calc (5 * k) * (5 * k) = 5 * (k * (5 * k)) := Nat.mul_assoc 5 k (5 * k)
    _ = 5 * (5 * (k * k)) := by rw [Nat.mul_left_comm k 5 k]
    _ = 25 * (k * k) := (Nat.mul_assoc 5 5 (k * k)).symm

theorem sigma_9 : sigma 9 = 13 := by decide
theorem sigma_25 : sigma 25 = 31 := by decide
theorem sigma_81 : sigma 81 = 121 := by decide
theorem sigma_169 : sigma 169 = 183 := by decide

theorem sigma_2025 : sigma 2025 = 3751 := by
  have h2025 : (2025 : Nat) = 81 * 25 := by decide
  rw [h2025, sigma_mul_coprime 81 25 (by decide), sigma_81, sigma_25]

theorem sigma_38025 : sigma 38025 = 73749 := by
  have h1 : (38025 : Nat) = (9 * 25) * 169 := by decide
  rw [h1, sigma_mul_coprime (9 * 25) 169 (by decide), sigma_mul_coprime 9 25 (by decide),
    sigma_9, sigma_25, sigma_169]

/-- Any friend of 10 is not divisible by 3. -/
theorem friend_not_div_three {N : Nat} (hN : IsFriendOf10 N) : ¬ (3 ∣ N) := by
  intro h3
  rcases friend_is_square hN with ⟨m, hm⟩
  have h3m : 3 ∣ m := prime_three.dvd_of_dvd_sq (hm ▸ h3)
  have h9 : 9 ∣ N := by
    rcases h3m with ⟨r, rfl⟩
    exact ⟨r * r, by rw [hm, Nat.mul_assoc, Nat.mul_left_comm r 3 r, ← Nat.mul_assoc]⟩
  have h25 : 25 ∣ N := friend_div_25 hN
  by_cases h81 : 81 ∣ N
  · have h2025 : 2025 ∣ N := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide) h81 h25
    rcases h2025 with ⟨k, rfl⟩
    have hk : k > 0 := by have := hN.1; omega
    have hge := sigma_mul_ge 2025 k (by omega) hk
    rw [sigma_2025] at hge
    have heq := hN.2.2
    omega
  · rcases h3m with ⟨r, hr⟩
    have hN_eq : N = 9 * (r * r) := by
      rw [hm, hr, Nat.mul_assoc, Nat.mul_left_comm r 3 r, ← Nat.mul_assoc]
    have hnot3r : ¬ (3 ∣ r) := by
      intro h3r
      rcases h3r with ⟨t, rfl⟩
      apply h81
      refine ⟨t * t, ?_⟩
      rw [hN_eq]
      calc 9 * ((3 * t) * (3 * t)) = 9 * (3 * (t * (3 * t))) := by rw [Nat.mul_assoc 3 t (3 * t)]
        _ = 9 * (3 * (3 * (t * t))) := by rw [Nat.mul_left_comm t 3 t]
        _ = 9 * (9 * (t * t)) := by rw [← Nat.mul_assoc 3 3 (t * t)]
        _ = 81 * (t * t) := (Nat.mul_assoc 9 9 (t * t)).symm
    have hcop_3r : Nat.Coprime 3 r := by
      have hg : Nat.gcd 3 r ∣ 3 := Nat.gcd_dvd_left 3 r
      rcases prime_three.2 _ hg with h1 | h3eq
      · exact h1
      · exfalso; apply hnot3r; rw [← h3eq]; exact Nat.gcd_dvd_right 3 r
    have hcop_9r2 : Nat.Coprime 9 (r * r) := by
      have h3_9 : (9 : Nat) = 3 * 3 := by decide
      rw [h3_9]
      exact (Nat.Coprime.mul_left hcop_3r hcop_3r).mul_right (Nat.Coprime.mul_left hcop_3r hcop_3r)
    have hsig : sigma N = 13 * sigma (r * r) := by
      rw [hN_eq, sigma_mul_coprime 9 (r * r) hcop_9r2, sigma_9]
    have h13_sig : 13 ∣ sigma N := ⟨sigma (r * r), hsig⟩
    have h13_9N : 13 ∣ 9 * N := by
      rw [← hN.2.2]
      exact Nat.dvd_trans h13_sig ⟨5, by rw [Nat.mul_comm]⟩
    have h13_N : 13 ∣ N := Nat.Coprime.dvd_of_dvd_mul_left (by decide) h13_9N
    have h13_m : 13 ∣ m := prime_thirteen.dvd_of_dvd_sq (hm ▸ h13_N)
    have h169_N : 169 ∣ N := by
      rcases h13_m with ⟨u, rfl⟩
      exact ⟨u * u, by rw [hm, Nat.mul_assoc, Nat.mul_left_comm u 13 u, ← Nat.mul_assoc]⟩
    have h225_N : 225 ∣ N := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide) h9 h25
    have h38025_N : 38025 ∣ N := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide) h225_N h169_N
    rcases h38025_N with ⟨k, rfl⟩
    have hk : k > 0 := by have := hN.1; omega
    have hge := sigma_mul_ge 38025 k (by omega) hk
    rw [sigma_38025] at hge
    have heq := hN.2.2
    omega

/-- Every prime factor of a friend of 10 is at least 5. -/
theorem friend_least_prime_five {N p : Nat} (hN : IsFriendOf10 N) (hp : IsPrime p) (hd : p ∣ N) :
    p ≥ 5 := by
  have hp2 : p ≥ 2 := hp.1
  have hne2 : p ≠ 2 := fun h => friend_odd hN (h ▸ hd)
  have hne3 : p ≠ 3 := fun h => friend_not_div_three hN (h ▸ hd)
  have hne4 : p ≠ 4 := by
    intro h4
    subst h4
    rcases hp.2 2 ⟨2, rfl⟩ with h | h <;> omega
  omega

/-- `9 ∣ σ(N)` for any friend of 10. -/
theorem friend_sigma_div_nine {N : Nat} (hN : IsFriendOf10 N) : 9 ∣ sigma N := by
  have h9 : 9 ∣ 5 * sigma N := ⟨N, by rw [hN.2.2]⟩
  exact Nat.Coprime.dvd_of_dvd_mul_left (by decide) h9

end Solitary10
