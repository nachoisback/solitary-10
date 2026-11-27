namespace Solitary10

/-- Divisors of `n` as a sorted duplicate-free list of positive natural numbers. -/
def divisors (n : Nat) : List Nat :=
  (List.range (n + 1)).filter (fun d => d > 0 && n % d == 0)

/-- Sum of divisors function `σ(n)`. -/
def sigma (n : Nat) : Nat :=
  (divisors n).sum

/-- Elementary primality predicate over `Nat`. -/
def IsPrime (p : Nat) : Prop :=
  p ≥ 2 ∧ ∀ d, d ∣ p → d = 1 ∨ d = p

/-- Decidable primality checker for concrete primes via bounded search. -/
def isPrimeBool (p : Nat) : Bool :=
  if p < 2 then false
  else ((List.range (p + 1)).filter (fun d => d ≥ 2 && d < p && p % d == 0)).isEmpty

theorem isPrime_of_isPrimeBool {p : Nat} (h : isPrimeBool p = true) : IsPrime p := by
  unfold isPrimeBool at h
  split at h
  · contradiction
  · rename_i hge
    have hp2 : p ≥ 2 := Nat.le_of_not_lt hge
    refine ⟨hp2, ?_⟩
    intro d hd
    by_cases hd1 : d = 1
    · exact Or.inl hd1
    · by_cases hdp : d = p
      · exact Or.inr hdp
      · exfalso
        have hd0 : d ≠ 0 := by
          intro h0
          subst h0
          simp at hd
          omega
        have hd_le : d ≤ p := Nat.le_of_dvd (by omega) hd
        have hd_lt : d < p := Nat.lt_of_le_of_ne hd_le hdp
        have hd_ge2 : d ≥ 2 := by omega
        have hmem_range : d ∈ List.range (p + 1) := List.mem_range.mpr (by omega)
        have hpred : (d ≥ 2 && d < p && p % d == 0) = true := by
          have hmod : p % d = 0 := Nat.mod_eq_zero_of_dvd hd
          simp [hd_ge2, hd_lt, hmod]
        have hmem_filt : d ∈ (List.range (p + 1)).filter (fun d => d ≥ 2 && d < p && p % d == 0) :=
          List.mem_filter.mpr ⟨hmem_range, hpred⟩
        cases hl : (List.range (p + 1)).filter (fun d => d ≥ 2 && d < p && p % d == 0) with
        | nil => rw [hl] at hmem_filt; cases hmem_filt
        | cons _ _ => rw [hl] at h; simp at h

theorem sigma_zero : sigma 0 = 0 := by decide
theorem sigma_one : sigma 1 = 1 := by decide
theorem sigma_10 : sigma 10 = 18 := by decide

theorem mem_divisors_iff {n d : Nat} :
    d ∈ divisors n ↔ d ≤ n ∧ d > 0 ∧ d ∣ n := by
  unfold divisors
  rw [List.mem_filter, List.mem_range]
  constructor
  · rintro ⟨hlt, hbool⟩
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hbool
    exact ⟨Nat.lt_succ_iff.mp hlt, hbool.1, Nat.dvd_of_mod_eq_zero hbool.2⟩
  · rintro ⟨hle, hpos, hdvd⟩
    refine ⟨Nat.lt_succ_of_le hle, ?_⟩
    simp [hpos, Nat.mod_eq_zero_of_dvd hdvd]

theorem nodup_filter (p : Nat → Bool) {l : List Nat} (h : l.Nodup) :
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

theorem divisors_nodup (n : Nat) : (divisors n).Nodup :=
  nodup_filter _ List.nodup_range

theorem le_sum_of_mem {a : Nat} {l : List Nat} (h : a ∈ l) : a ≤ l.sum := by
  induction l with
  | nil => cases h
  | cons x xs ih =>
    simp only [List.mem_cons] at h
    simp only [List.sum_cons]
    rcases h with rfl | hxs
    · omega
    · have := ih hxs; omega

theorem sum_eq_filter_add (l : List Nat) (p : Nat → Bool) :
    l.sum = (l.filter p).sum + (l.filter (fun x => !p x)).sum := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.filter_cons, List.sum_cons]
    cases hpx : p x <;> simp <;> omega

theorem sum_map_le_sum_of_nodup {l₁ l₂ : List Nat} {f : Nat → Nat}
    (hnodup : l₁.Nodup)
    (hinj : ∀ x y, x ∈ l₁ → y ∈ l₁ → f x = f y → x = y)
    (hmem : ∀ x, x ∈ l₁ → f x ∈ l₂) :
    (l₁.map f).sum ≤ l₂.sum := by
  induction l₁ generalizing l₂ with
  | nil => simp
  | cons a t ih =>
    have hnodup_cons := List.nodup_cons.mp hnodup
    have ha_not_t : a ∉ t := hnodup_cons.1
    have ht_nodup : t.Nodup := hnodup_cons.2
    have hfa_mem : f a ∈ l₂ := hmem a (by simp)
    let rest := l₂.filter (fun z => !(z == f a))
    have hsum_l2 : l₂.sum = (l₂.filter (fun z => z == f a)).sum + rest.sum :=
      sum_eq_filter_add l₂ (fun z => z == f a)
    have hfa_ge : f a ≤ (l₂.filter (fun z => z == f a)).sum := by
      have hmem_f : f a ∈ l₂.filter (fun z => z == f a) :=
        List.mem_filter.mpr ⟨hfa_mem, by simp⟩
      exact le_sum_of_mem hmem_f
    have ht_sub : (t.map f).sum ≤ rest.sum := by
      apply ih ht_nodup
      · intro x y hx hy hxy
        exact hinj x y (by simp [hx]) (by simp [hy]) hxy
      · intro x hx
        have hfx_l2 : f x ∈ l₂ := hmem x (by simp [hx])
        have hne : f x ≠ f a := by
          intro heq
          have : x = a := hinj x a (by simp [hx]) (by simp) heq
          exact ha_not_t (this ▸ hx)
        exact List.mem_filter.mpr ⟨hfx_l2, by simp [hne]⟩
    simp only [List.map_cons, List.sum_cons]
    omega

theorem sum_map_mul (l : List Nat) (k : Nat) :
    (l.map (fun d => k * d)).sum = k * l.sum := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp [List.map_cons, List.sum_cons, ih, Nat.mul_add]

theorem sigma_mul_ge (a k : Nat) (_ha : a > 0) (hk : k > 0) :
    sigma (a * k) ≥ k * sigma a := by
  unfold sigma
  rw [← sum_map_mul (divisors a) k]
  apply sum_map_le_sum_of_nodup (divisors_nodup a)
  · intro x y _ _ hxy
    exact Nat.eq_of_mul_eq_mul_left hk hxy
  · intro x hx
    rw [mem_divisors_iff] at hx ⊢
    rcases hx with ⟨hx_le, hx_pos, hx_dvd⟩
    refine ⟨?_, Nat.mul_pos hk hx_pos, ?_⟩
    · calc k * x = x * k := Nat.mul_comm k x
        _ ≤ a * k := Nat.mul_le_mul_right k hx_le
    · rcases hx_dvd with ⟨m, rfl⟩
      exact ⟨m, by rw [Nat.mul_comm k x, Nat.mul_assoc, Nat.mul_comm m k, ← Nat.mul_assoc]⟩

theorem sigma_mul_gt (a k : Nat) (ha : a > 0) (hk : k > 1) :
    sigma (a * k) > k * sigma a := by
  have hk_pos : k > 0 := by omega
  have h1_mem : 1 ∈ divisors (a * k) := by
    rw [mem_divisors_iff]
    exact ⟨Nat.mul_pos ha hk_pos, by omega, Nat.one_dvd _⟩
  let rest := (divisors (a * k)).filter (fun z => !(z == 1))
  have hsplit : sigma (a * k) = ((divisors (a * k)).filter (fun z => z == 1)).sum + rest.sum := by
    unfold sigma
    exact sum_eq_filter_add (divisors (a * k)) (fun z => z == 1)
  have h1_ge : 1 ≤ ((divisors (a * k)).filter (fun z => z == 1)).sum := by
    have hm : 1 ∈ (divisors (a * k)).filter (fun z => z == 1) :=
      List.mem_filter.mpr ⟨h1_mem, by simp⟩
    exact le_sum_of_mem hm
  have hrest_ge : k * sigma a ≤ rest.sum := by
    unfold sigma
    rw [← sum_map_mul (divisors a) k]
    apply sum_map_le_sum_of_nodup (divisors_nodup a)
    · intro x y _ _ hxy
      exact Nat.eq_of_mul_eq_mul_left hk_pos hxy
    · intro x hx
      rw [mem_divisors_iff] at hx
      rcases hx with ⟨hx_le, hx_pos, hx_dvd⟩
      have hkx_mem : k * x ∈ divisors (a * k) := by
        rw [mem_divisors_iff]
        refine ⟨?_, Nat.mul_pos hk_pos hx_pos, ?_⟩
        · calc k * x = x * k := Nat.mul_comm k x
            _ ≤ a * k := Nat.mul_le_mul_right k hx_le
        · rcases hx_dvd with ⟨m, rfl⟩
          exact ⟨m, by rw [Nat.mul_comm k x, Nat.mul_assoc, Nat.mul_comm m k, ← Nat.mul_assoc]⟩
      have hne1 : k * x ≠ 1 := by
        intro h1
        have : k ≤ 1 := by
          calc k = k * 1 := (Nat.mul_one k).symm
            _ ≤ k * x := Nat.mul_le_mul_left k hx_pos
            _ = 1 := h1
        omega
      exact List.mem_filter.mpr ⟨hkx_mem, by simp [hne1]⟩
  omega

/-- Coprime divisor characterization: if `gcd a b = 1` and `d ∣ a * b`,
    then `d = Nat.gcd d a * Nat.gcd d b`. -/
theorem dvd_coprime_decomp {a b d : Nat} (hcop : Nat.gcd a b = 1) (hd : d ∣ a * b) :
    Nat.gcd d a ∣ a ∧ Nat.gcd d b ∣ b ∧ d = Nat.gcd d a * Nat.gcd d b := by
  have hda : Nat.gcd d a ∣ a := Nat.gcd_dvd_right d a
  have hdb : Nat.gcd d b ∣ b := Nat.gcd_dvd_right d b
  have hcop_g : Nat.gcd (Nat.gcd d a) (Nat.gcd d b) = 1 := by
    have hd1 : Nat.gcd (Nat.gcd d a) (Nat.gcd d b) ∣ a := Nat.dvd_trans (Nat.gcd_dvd_left _ _) hda
    have hd2 : Nat.gcd (Nat.gcd d a) (Nat.gcd d b) ∣ b := Nat.dvd_trans (Nat.gcd_dvd_right _ _) hdb
    have hd12 : Nat.gcd (Nat.gcd d a) (Nat.gcd d b) ∣ Nat.gcd a b := Nat.dvd_gcd hd1 hd2
    rw [hcop] at hd12
    exact Nat.eq_one_of_dvd_one hd12
  have h_mul_dvd : Nat.gcd d a * Nat.gcd d b ∣ d :=
    Nat.Coprime.mul_dvd_of_dvd_of_dvd hcop_g (Nat.gcd_dvd_left d a) (Nat.gcd_dvd_left d b)
  have hd_dvd_mul : d ∣ Nat.gcd d a * Nat.gcd d b := by
    by_cases hd0 : d = 0
    · subst hd0
      have hab0 : a * b = 0 := Nat.eq_zero_of_zero_dvd hd
      rcases Nat.mul_eq_zero.mp hab0 with rfl | rfl <;> simp
    · have h1 : d ∣ Nat.gcd d a * b := by
        have hda_eq : Nat.gcd d a * b = Nat.gcd (d * b) (a * b) := (Nat.gcd_mul_right d b a).symm
        rw [hda_eq]
        exact Nat.dvd_gcd (Nat.dvd_mul_right d b) hd
      rcases Nat.gcd_dvd_left d a with ⟨m, hm⟩
      have hga_pos : Nat.gcd d a > 0 := by
        apply Nat.pos_of_ne_zero
        intro h0
        have : d = 0 := by simp [h0] at hm; exact hm
        exact hd0 this
      have hm_dvd_b : m ∣ b := by
        have h1' : Nat.gcd d a * m ∣ Nat.gcd d a * b := by
          calc Nat.gcd d a * m = d := hm.symm
            _ ∣ Nat.gcd d a * b := h1
        exact Nat.dvd_of_mul_dvd_mul_left hga_pos h1'
      have hm_dvd_d : m ∣ d := ⟨Nat.gcd d a, by calc d = Nat.gcd d a * m := hm
        _ = m * Nat.gcd d a := Nat.mul_comm _ _⟩
      have hm_dvd_db : m ∣ Nat.gcd d b := Nat.dvd_gcd hm_dvd_d hm_dvd_b
      rcases hm_dvd_db with ⟨k, hk⟩
      exact ⟨k, by
        calc Nat.gcd d a * Nat.gcd d b = Nat.gcd d a * (m * k) := by rw [hk]
          _ = (Nat.gcd d a * m) * k := (Nat.mul_assoc _ _ _).symm
          _ = d * k := by rw [← hm]⟩
  exact ⟨hda, hdb, Nat.dvd_antisymm hd_dvd_mul h_mul_dvd⟩

theorem nodup_map_inj {α β : Type} (f : α → β) {l : List α}
    (hl : l.Nodup) (hinj : ∀ x y, x ∈ l → y ∈ l → f x = f y → x = y) :
    (l.map f).Nodup := by
  induction l with
  | nil => simp
  | cons a t ih =>
    have hc := List.nodup_cons.mp hl
    simp only [List.map_cons, List.nodup_cons]
    refine ⟨?_, ih hc.2 (fun x y hx hy => hinj x y (by simp [hx]) (by simp [hy]))⟩
    intro hmem
    rcases List.mem_map.mp hmem with ⟨x, hx, hfx⟩
    have heq : x = a := hinj x a (by simp [hx]) (by simp) hfx
    exact hc.1 (heq ▸ hx)

theorem nodup_flatMap_disjoint {α β : Type} (g : α → List β) {l : List α}
    (hl : l.Nodup)
    (hsingle : ∀ a, a ∈ l → (g a).Nodup)
    (hdisj : ∀ a b, a ∈ l → b ∈ l → a ≠ b → ∀ z, z ∈ g a → z ∉ g b) :
    (l.flatMap g).Nodup := by
  induction l with
  | nil => simp
  | cons a t ih =>
    have hc := List.nodup_cons.mp hl
    simp only [List.flatMap_cons]
    rw [List.nodup_append]
    refine ⟨hsingle a (by simp), ih hc.2 (fun x hx => hsingle x (by simp [hx])) ?_, ?_⟩
    · intro x y hx hy hne z hz
      exact hdisj x y (by simp [hx]) (by simp [hy]) hne z hz
    · intro z hza w hzflat heq
      subst heq
      rcases List.mem_flatMap.mp hzflat with ⟨b, hbt, hzb⟩
      have hne : a ≠ b := fun heq => hc.1 (heq ▸ hbt)
      exact hdisj a b (by simp) (by simp [hbt]) hne z hza hzb

/-- Multiplicativity of `σ` for coprime arguments: `gcd a b = 1 → σ(a * b) = σ(a) * σ(b)`. -/
theorem sigma_mul_coprime (a b : Nat) (hcop : Nat.gcd a b = 1) :
    sigma (a * b) = sigma a * sigma b := by
  by_cases ha0 : a = 0
  · subst ha0; simp [sigma_zero]
  by_cases hb0 : b = 0
  · subst hb0; simp [sigma_zero]
  have ha_pos : a > 0 := Nat.pos_of_ne_zero ha0
  have hb_pos : b > 0 := Nat.pos_of_ne_zero hb0
  let pairs := (divisors a).flatMap (fun x => (divisors b).map (fun y => x * y))
  have hpairs_sum : pairs.sum = sigma a * sigma b := by
    unfold pairs sigma
    induction (divisors a) with
    | nil => simp
    | cons x xs ih =>
      simp only [List.flatMap_cons, List.sum_append, List.sum_cons, Nat.add_mul]
      rw [← sum_map_mul (divisors b) x, ih]
  have h_inj : ∀ x₁ y₁ x₂ y₂,
      x₁ ∈ divisors a → y₁ ∈ divisors b →
      x₂ ∈ divisors a → y₂ ∈ divisors b →
      x₁ * y₁ = x₂ * y₂ → x₁ = x₂ ∧ y₁ = y₂ := by
    intro x₁ y₁ x₂ y₂ hx₁ hy₁ hx₂ hy₂ heq
    rw [mem_divisors_iff] at hx₁ hy₁ hx₂ hy₂
    have hcop_x1_y2 : Nat.gcd x₁ y₂ = 1 :=
      Nat.eq_one_of_dvd_one (hcop ▸ Nat.dvd_gcd (Nat.dvd_trans (Nat.gcd_dvd_left _ _) hx₁.2.2) (Nat.dvd_trans (Nat.gcd_dvd_right _ _) hy₂.2.2))
    have hcop_x2_y1 : Nat.gcd x₂ y₁ = 1 :=
      Nat.eq_one_of_dvd_one (hcop ▸ Nat.dvd_gcd (Nat.dvd_trans (Nat.gcd_dvd_left _ _) hx₂.2.2) (Nat.dvd_trans (Nat.gcd_dvd_right _ _) hy₁.2.2))
    have hx1_dvd : x₁ ∣ x₂ := Nat.Coprime.dvd_of_dvd_mul_right hcop_x1_y2 ⟨y₁, by rw [Nat.mul_comm, heq, Nat.mul_comm]⟩
    have hx2_dvd : x₂ ∣ x₁ := Nat.Coprime.dvd_of_dvd_mul_right hcop_x2_y1 ⟨y₂, by rw [Nat.mul_comm, ← heq, Nat.mul_comm]⟩
    have hx_eq : x₁ = x₂ := Nat.dvd_antisymm hx1_dvd hx2_dvd
    subst hx_eq
    exact ⟨rfl, Nat.eq_of_mul_eq_mul_left hx₁.2.1 heq⟩
  have hpairs_nodup : pairs.Nodup := by
    apply nodup_flatMap_disjoint _ (divisors_nodup a)
    · intro x hx
      apply nodup_map_inj _ (divisors_nodup b)
      intro y₁ y₂ hy₁ hy₂ heq
      exact (h_inj x y₁ x y₂ hx hy₁ hx hy₂ heq).2
    · intro x₁ x₂ hx₁ hx₂ hne z hz₁ hz₂
      rcases List.mem_map.mp hz₁ with ⟨y₁, hy₁, rfl⟩
      rcases List.mem_map.mp hz₂ with ⟨y₂, hy₂, heq⟩
      exact hne (h_inj x₁ y₁ x₂ y₂ hx₁ hy₁ hx₂ hy₂ heq.symm).1
  have h_le : sigma a * sigma b ≤ sigma (a * b) := by
    rw [← hpairs_sum]
    unfold sigma
    have hmap := sum_map_le_sum_of_nodup (l₁ := pairs) (l₂ := divisors (a * b)) (f := id)
      hpairs_nodup (fun _ _ _ _ h => h)
    have hid : pairs.map id = pairs := by induction pairs <;> simp [*]
    rw [hid] at hmap
    apply hmap
    intro z hz
    unfold pairs at hz
    simp only [List.mem_flatMap, List.mem_map] at hz
    rcases hz with ⟨x, hx, y, hy, rfl⟩
    rw [mem_divisors_iff] at hx hy ⊢
    exact ⟨Nat.mul_le_mul hx.1 hy.1, Nat.mul_pos hx.2.1 hy.2.1, Nat.mul_dvd_mul hx.2.2 hy.2.2⟩
  have h_ge : sigma (a * b) ≤ sigma a * sigma b := by
    rw [← hpairs_sum]
    unfold sigma
    have hmap := sum_map_le_sum_of_nodup (l₁ := divisors (a * b)) (l₂ := pairs) (f := id)
      (divisors_nodup (a * b)) (fun _ _ _ _ h => h)
    have hid : (divisors (a * b)).map id = divisors (a * b) := by
      induction (divisors (a * b)) <;> simp [*]
    rw [hid] at hmap
    apply hmap
    intro d hd
    rw [mem_divisors_iff] at hd
    rcases hd with ⟨_, _, hd_dvd⟩
    rcases dvd_coprime_decomp hcop hd_dvd with ⟨hda, hdb, hdeq⟩
    have hga_pos : Nat.gcd d a > 0 := Nat.pos_of_ne_zero (fun h0 => by simp [h0] at hdeq; omega)
    have hgb_pos : Nat.gcd d b > 0 := Nat.pos_of_ne_zero (fun h0 => by simp [h0] at hdeq; omega)
    have hmem_a : Nat.gcd d a ∈ divisors a :=
      mem_divisors_iff.mpr ⟨Nat.le_of_dvd ha_pos hda, hga_pos, hda⟩
    have hmem_b : Nat.gcd d b ∈ divisors b :=
      mem_divisors_iff.mpr ⟨Nat.le_of_dvd hb_pos hdb, hgb_pos, hdb⟩
    unfold pairs
    simp only [List.mem_flatMap, List.mem_map]
    exact ⟨Nat.gcd d a, hmem_a, Nat.gcd d b, hmem_b, hdeq.symm⟩
  omega

/-- Every divisor of an odd positive number is odd. -/
theorem odd_of_dvd_odd {n d : Nat} (hodd : n % 2 = 1) (hd : d ∣ n) : d % 2 = 1 := by
  rcases hd with ⟨k, rfl⟩
  rw [Nat.mul_mod] at hodd
  rcases Nat.mod_two_eq_zero_or_one d with hd0 | hd1
  · simp [hd0] at hodd
  · exact hd1

/-- Parity theorem: if `n > 0` is odd and `σ(n)` is odd, then `n` is a perfect square. -/
theorem sigma_odd_imp_square (n : Nat) (hn : n > 0) (hodd_n : n % 2 = 1) (hodd_s : sigma n % 2 = 1) :
    ∃ m, n = m * m := by
  by_cases hsq : ∃ m, n = m * m
  · exact hsq
  · exfalso
    let lo := (divisors n).filter (fun d => d * d < n)
    let hi := (divisors n).filter (fun d => n < d * d)
    have hsum_split : sigma n = lo.sum + ((divisors n).filter (fun d => !(d * d < n))).sum := by
      unfold sigma lo
      exact sum_eq_filter_add (divisors n) (fun d => d * d < n)
    have hno_eq : ∀ d ∈ divisors n, (!(decide (d * d < n))) = decide (n < d * d) := by
      intro d _
      by_cases h1 : d * d < n <;> by_cases h2 : n < d * d
      · omega
      · simp [h1, h2]
      · simp [h1, h2]
      · exfalso
        have heq : d * d = n := by omega
        exact hsq ⟨d, heq.symm⟩
    have hfilt_eq : (divisors n).filter (fun d => !(d * d < n)) = hi := by
      apply List.filter_congr
      intro d hd
      exact hno_eq d hd
    rw [hfilt_eq] at hsum_split
    have hbij_1 : (lo.map (fun d => n / d)).sum ≤ hi.sum := by
      apply sum_map_le_sum_of_nodup (nodup_filter _ (divisors_nodup n))
      · intro x y hx hy hxy
        rw [List.mem_filter, mem_divisors_iff] at hx hy
        have hx_eq : x * (n / x) = n := Nat.mul_div_cancel' hx.1.2.2
        have hy_eq : y * (n / y) = n := Nat.mul_div_cancel' hy.1.2.2
        have hpos_q : n / y > 0 := by rw [← hxy]; exact Nat.div_pos hx.1.1 hx.1.2.1
        rw [hxy] at hx_eq
        have : x * (n / y) = y * (n / y) := hx_eq.trans hy_eq.symm
        exact Nat.eq_of_mul_eq_mul_right hpos_q this
      · intro x hx
        rw [List.mem_filter, mem_divisors_iff] at hx
        rcases hx with ⟨⟨hx_le, hx_pos, hx_dvd⟩, hx_sq⟩
        simp only [decide_eq_true_eq] at hx_sq
        have hq_pos : n / x > 0 := Nat.div_pos hx_le hx_pos
        have hq_dvd : n / x ∣ n := Nat.div_dvd_of_dvd hx_dvd
        have hq_le : n / x ≤ n := Nat.le_of_dvd hn hq_dvd
        have h_mul : x * (n / x) = n := Nat.mul_div_cancel' hx_dvd
        have hx_lt_q : x < n / x := by
          apply Nat.lt_of_not_le
          intro hle
          have : x * (n / x) ≤ x * x := Nat.mul_le_mul_left x hle
          omega
        have hq_sq : n < (n / x) * (n / x) := by
          calc n = x * (n / x) := h_mul.symm
            _ < (n / x) * (n / x) := Nat.mul_lt_mul_of_pos_right hx_lt_q hq_pos
        exact List.mem_filter.mpr ⟨mem_divisors_iff.mpr ⟨hq_le, hq_pos, hq_dvd⟩, by simp [hq_sq]⟩
    have hbij_2 : hi.sum ≤ (lo.map (fun d => n / d)).sum := by
      have hi_nodup : hi.Nodup := nodup_filter _ (divisors_nodup n)
      have hmap := sum_map_le_sum_of_nodup (l₁ := hi) (l₂ := lo.map (fun d => n / d)) (f := id)
        hi_nodup (fun _ _ _ _ h => h)
      have hid : hi.map id = hi := by induction hi <;> simp [*]
      rw [hid] at hmap
      apply hmap
      intro y hy
      rw [List.mem_filter, mem_divisors_iff] at hy
      rcases hy with ⟨⟨hy_le, hy_pos, hy_dvd⟩, hy_sq⟩
      simp only [decide_eq_true_eq] at hy_sq
      let x := n / y
      have hx_pos : x > 0 := Nat.div_pos hy_le hy_pos
      have hx_dvd : x ∣ n := Nat.div_dvd_of_dvd hy_dvd
      have hx_le : x ≤ n := Nat.le_of_dvd hn hx_dvd
      have h_mul : y * x = n := Nat.mul_div_cancel' hy_dvd
      have hx_lt_y : x < y := by
        apply Nat.lt_of_not_le
        intro hle
        have : y * y ≤ y * x := Nat.mul_le_mul_left y hle
        omega
      have hx_sq : x * x < n := by
        calc x * x < x * y := Nat.mul_lt_mul_of_pos_left hx_lt_y hx_pos
          _ = n := by rw [Nat.mul_comm, h_mul]
      have hx_lo : x ∈ lo :=
        List.mem_filter.mpr ⟨mem_divisors_iff.mpr ⟨hx_le, hx_pos, hx_dvd⟩, by simp [hx_sq]⟩
      have h_div_back : n / x = y := by
        have : x * y = n := by rw [Nat.mul_comm, h_mul]
        exact Nat.div_eq_of_eq_mul_left hx_pos (by rw [Nat.mul_comm, this])
      exact List.mem_map.mpr ⟨x, hx_lo, h_div_back⟩
    have hhi_eq : hi.sum = (lo.map (fun d => n / d)).sum := by omega
    have hpair_even : (lo.sum + (lo.map (fun d => n / d)).sum) % 2 = 0 := by
      have h_all : ∀ d ∈ lo, d % 2 = 1 ∧ (n / d) % 2 = 1 := by
        intro d hd
        rw [List.mem_filter, mem_divisors_iff] at hd
        exact ⟨odd_of_dvd_odd hodd_n hd.1.2.2, odd_of_dvd_odd hodd_n (Nat.div_dvd_of_dvd hd.1.2.2)⟩
      have hgen : ∀ l : List Nat, (∀ d ∈ l, d % 2 = 1 ∧ (n / d) % 2 = 1) →
          (l.sum + (l.map (fun d => n / d)).sum) % 2 = 0 := by
        intro l hl
        induction l with
        | nil => simp
        | cons d ds ih =>
          have h1 := hl d (by simp)
          have h2 := ih (fun x hx => hl x (by simp [hx]))
          simp only [List.sum_cons, List.map_cons]
          omega
      exact hgen lo h_all
    omega

/-- Geometric series identity for prime powers: `(p - 1) * ∑_{i=0}^k p^i + 1 = p^(k+1)`. -/
theorem geom_sum_mul_sub (p k : Nat) (hp : p ≥ 1) :
    (p - 1) * ((List.range (k + 1)).map (fun i => p ^ i)).sum + 1 = p ^ (k + 1) := by
  induction k with
  | zero =>
    simp [List.range_succ, Nat.pow_zero, Nat.pow_one]
    omega
  | succ k ih =>
    rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
    have hpow : p ^ (k + 2) = p ^ (k + 1) * p := Nat.pow_succ p (k + 1)
    have hd : (p - 1) * (((List.range (k + 1)).map (fun i => p ^ i)).sum + p ^ (k + 1))
        = (p - 1) * ((List.range (k + 1)).map (fun i => p ^ i)).sum + (p - 1) * p ^ (k + 1) :=
      Nat.mul_add _ _ _
    have hstep : (p - 1) * p ^ (k + 1) + p ^ (k + 1) = p * p ^ (k + 1) := by
      calc (p - 1) * p ^ (k + 1) + p ^ (k + 1)
          = (p - 1) * p ^ (k + 1) + 1 * p ^ (k + 1) := by rw [Nat.one_mul]
        _ = (p - 1 + 1) * p ^ (k + 1) := (Nat.add_mul _ _ _).symm
        _ = p * p ^ (k + 1) := by rw [Nat.sub_add_cancel hp]
    rw [hd, hpow, Nat.mul_comm (p ^ (k + 1)) p]
    omega

/-- Divisors of a prime power `p^k` are precisely `{p^i | 0 ≤ i ≤ k}`. -/
theorem dvd_prime_pow_iff {p k d : Nat} (hp : IsPrime p) :
    d ∣ p ^ k ↔ ∃ i, i ≤ k ∧ d = p ^ i := by
  constructor
  · intro hd
    induction k generalizing d with
    | zero =>
      simp at hd
      exact ⟨0, Nat.le_refl 0, hd⟩
    | succ k ih =>
      by_cases hpd : p ∣ d
      · rcases hpd with ⟨m, rfl⟩
        have hp_pos : p > 0 := by have := hp.1; omega
        rw [Nat.pow_succ'] at hd
        have hm_dvd : m ∣ p ^ k := Nat.dvd_of_mul_dvd_mul_left hp_pos hd
        rcases ih hm_dvd with ⟨i, hi, rfl⟩
        exact ⟨i + 1, Nat.succ_le_succ hi, by rw [Nat.pow_succ, Nat.mul_comm]⟩
      · have hcop : Nat.gcd p d = 1 := by
          have hg_dvd_p : Nat.gcd p d ∣ p := Nat.gcd_dvd_left p d
          rcases hp.2 _ hg_dvd_p with h1 | hp_eq
          · exact h1
          · exfalso; apply hpd; rw [← hp_eq]; exact Nat.gcd_dvd_right p d
        have hcop_dp : Nat.Coprime d p := by
          unfold Nat.Coprime
          rw [Nat.gcd_comm]
          exact hcop
        have hcop_pow : Nat.Coprime d (p ^ (k + 1)) :=
          Nat.Coprime.pow_right (k + 1) hcop_dp
        have hd1 : d ∣ 1 := Nat.Coprime.dvd_of_dvd_mul_left hcop_pow (by rw [Nat.mul_one]; exact hd)
        exact ⟨0, Nat.zero_le _, Nat.eq_one_of_dvd_one hd1⟩
  · rintro ⟨i, hi, rfl⟩
    exact Nat.pow_dvd_pow p hi

theorem sigma_prime_pow (p k : Nat) (hp : IsPrime p) :
    sigma (p ^ k) = ((List.range (k + 1)).map (fun i => p ^ i)).sum := by
  have hp_pos : p > 0 := by have := hp.1; omega
  have hpow_pos : ∀ i, p ^ i > 0 := fun i => Nat.pow_pos hp_pos
  let geom := (List.range (k + 1)).map (fun i => p ^ i)
  have h1 : geom.sum ≤ sigma (p ^ k) := by
    unfold sigma geom
    apply sum_map_le_sum_of_nodup List.nodup_range
    · intro i j _ _ heq
      rcases Nat.lt_trichotomy i j with hij | rfl | hji
      · have : p ^ i < p ^ j := Nat.pow_lt_pow_right hp.1 hij; omega
      · rfl
      · have : p ^ j < p ^ i := Nat.pow_lt_pow_right hp.1 hji; omega
    · intro i hi
      rw [List.mem_range] at hi
      rw [mem_divisors_iff]
      have hik : i ≤ k := Nat.lt_succ_iff.mp hi
      exact ⟨Nat.pow_le_pow_right hp_pos hik, hpow_pos i, Nat.pow_dvd_pow p hik⟩
  have h2 : sigma (p ^ k) ≤ geom.sum := by
    unfold sigma
    have hmap := sum_map_le_sum_of_nodup (l₁ := divisors (p ^ k)) (l₂ := geom) (f := id)
      (divisors_nodup _) (fun _ _ _ _ h => h)
    have hid : (divisors (p ^ k)).map id = divisors (p ^ k) := by
      induction (divisors (p ^ k)) <;> simp [*]
    rw [hid] at hmap
    apply hmap
    intro d hd
    rw [mem_divisors_iff] at hd
    rcases (dvd_prime_pow_iff hp).mp hd.2.2 with ⟨i, hi, rfl⟩
    exact List.mem_map.mpr ⟨i, List.mem_range.mpr (Nat.lt_succ_of_le hi), rfl⟩
  change sigma (p ^ k) = geom.sum
  omega

theorem sigma_prime_pow_mul_sub (p k : Nat) (hp : IsPrime p) :
    (p - 1) * sigma (p ^ k) + 1 = p ^ (k + 1) := by
  rw [sigma_prime_pow p k hp]
  exact geom_sum_mul_sub p k (by have := hp.1; omega)

theorem sigma_prime_pow_bound (p k : Nat) (hp : IsPrime p) :
    (p - 1) * sigma (p ^ k) < p ^ (k + 1) := by
  have h := sigma_prime_pow_mul_sub p k hp
  omega

end Solitary10
