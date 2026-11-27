import Solitary10.Sigma
import Solitary10.Structural
import Solitary10.OmegaSix
import Solitary10.Advanced

namespace Solitary10

/-!
# Soundness of Deterministic Refutation Certificates

Self-contained kernel-verified checker (`checkCert`) for branch-and-bound refutation
trees on `IsFriendOf10 N`:
- Pratt primality certificates (`checkPratt` -> `IsPrime`) via pigeonhole on `List.Nodup`
- Elementary Fermat's Little Theorem and Zero-Zsigmondy `v_5` bound (`vp 5 N - 1 ≤ c5 * (c5 - 1)`)
- Fast `O(log e)` geometric-sum `sigmaPowFast` proved equal to `sigma (p ^ e)`
- Rational upper/lower abundancy bounds, `v3`/`v5`/mod-4/mod-8 pruning, forced factors,
  Zero-Zsigmondy order refutation, `splitFree`, and composite-witnessed `branchPrime`.
-/

-- ============================================================================
-- Section 1: Modular arithmetic helpers, powMod & Pratt primality soundness
-- ============================================================================

theorem mod_eq_imp_sub_dvd {A B p : Nat} (hle : B ≤ A) (heq : A % p = B % p) :
    p ∣ A - B := by
  by_cases hp0 : p = 0
  · subst hp0; simp at heq; subst heq
    rw [Nat.sub_self]
    exact Nat.dvd_zero 0
  · have h1 : A = p * (A / p) + A % p := (Nat.div_add_mod A p).symm
    have h2 : B = p * (B / p) + B % p := (Nat.div_add_mod B p).symm
    have hq_le : B / p ≤ A / p := by
      by_cases hgt : A / p < B / p
      · exfalso
        have hlt : A / p + 1 ≤ B / p := hgt
        have hm : p * (A / p + 1) ≤ p * (B / p) := Nat.mul_le_mul_left p hlt
        have hmod_lt : A % p < p := Nat.mod_lt A (Nat.pos_of_ne_zero hp0)
        have h_eq1 : p * (A / p + 1) = p * (A / p) + p := by rw [Nat.mul_add, Nat.mul_one]
        omega
      · omega
    refine ⟨A / p - B / p, ?_⟩
    rw [Nat.mul_sub]
    omega

def powModAux : Nat → Nat → Nat → Nat → Nat
  | 0, _, _, m => 1 % m
  | fuel + 1, base, exp, m =>
    if exp == 0 then 1 % m
    else
      let half := powModAux fuel base (exp / 2) m
      let sq := (half * half) % m
      if exp % 2 == 1 then (sq * (base % m)) % m else sq

def powMod (base exp m : Nat) : Nat :=
  if exp < 340282366920938463463374607431768211456 then
    powModAux 128 base exp m
  else
    base ^ exp % m

theorem powModAux_eq : ∀ (fuel base exp m : Nat), exp < 2 ^ fuel →
    powModAux fuel base exp m = base ^ exp % m := by
  intro fuel
  induction fuel with
  | zero =>
    intro base exp m hlt
    have : exp = 0 := by simp at hlt; omega
    subst this; simp [powModAux]
  | succ fuel ih =>
    intro base exp m hlt
    unfold powModAux
    by_cases h0 : exp = 0
    · subst h0; simp
    · have hhalf_lt : exp / 2 < 2 ^ fuel := by
        have h2 : 2 ^ (fuel + 1) = 2 * 2 ^ fuel := by rw [Nat.pow_succ, Nat.mul_comm]
        omega
      have ih_res := ih base (exp / 2) m hhalf_lt
      have hb0 : (exp == 0) = false := by simp [h0]
      simp only [hb0, Bool.false_eq_true, ↓reduceIte]
      rw [ih_res]
      have heven_pow : base ^ (2 * (exp / 2)) = base ^ (exp / 2) * base ^ (exp / 2) := by
        rw [Nat.two_mul, Nat.pow_add]
      have hsq : ((base ^ (exp / 2) % m) * (base ^ (exp / 2) % m)) % m = base ^ (2 * (exp / 2)) % m := by
        rw [← Nat.mul_mod, ← heven_pow]
      by_cases hodd : exp % 2 = 1
      · have hbo : (exp % 2 == 1) = true := by simp [hodd]
        have hexp_eq : exp = 2 * (exp / 2) + 1 := by omega
        simp only [hbo, ↓reduceIte]
        rw [hsq, ← Nat.mul_mod]
        conv => rhs; rw [hexp_eq, Nat.pow_succ]
      · have hbo : (exp % 2 == 1) = false := by simp [hodd]
        have hexp_eq : exp = 2 * (exp / 2) := by omega
        simp only [hbo, Bool.false_eq_true, ↓reduceIte]
        rw [hsq]
        conv => rhs; rw [hexp_eq]

theorem powMod_eq (base exp m : Nat) : powMod base exp m = base ^ exp % m := by
  unfold powMod
  by_cases hlt : exp < 340282366920938463463374607431768211456
  · simp only [hlt, ↓reduceIte]
    exact powModAux_eq 128 base exp m (by simpa using hlt)
  · simp [hlt]

def vpFastAux : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | fuel + 1, p, n =>
    if p ≥ 2 && n > 0 && n % p == 0 then 1 + vpFastAux fuel p (n / p) else 0

def vpFast (p n : Nat) : Nat :=
  if n < 340282366920938463463374607431768211456 then vpFastAux 128 p n else vp p n

theorem vpFastAux_eq : ∀ (fuel p n : Nat), p ≥ 2 → n > 0 → n < 2 ^ fuel →
    vpFastAux fuel p n = vp p n := by
  intro fuel
  induction fuel with
  | zero =>
    intro p n _ hn hlt
    simp at hlt
    omega
  | succ fuel ih =>
    intro p n hp hn hlt
    unfold vpFastAux
    conv => rhs; unfold vp
    by_cases hdiv : n % p = 0
    · have hdiv_pos : n / p > 0 := Nat.div_pos (Nat.le_of_dvd hn (Nat.dvd_of_mod_eq_zero hdiv)) (by omega)
      have hdiv_lt : n / p < 2 ^ fuel := by
        have h2 : 2 ^ (fuel + 1) = 2 * 2 ^ fuel := by rw [Nat.pow_succ, Nat.mul_comm]
        have hle : n / p ≤ n / 2 := Nat.div_le_div_left hp (by decide : 0 < 2)
        omega
      simp [hp, hn, hdiv, ih p (n / p) hp hdiv_pos hdiv_lt]
    · simp [hdiv]

theorem vpFast_eq {p n : Nat} (hp : p ≥ 2) (hn : n > 0) : vpFast p n = vp p n := by
  unfold vpFast
  by_cases hlt : n < 340282366920938463463374607431768211456
  · simp only [hlt, ↓reduceIte]
    exact vpFastAux_eq 128 p n hp hn (by simpa using hlt)
  · simp [hlt]

inductive PrattCert where
  | small : PrattCert
  | pratt : (a : Nat) → (facs : List (Nat × Nat × PrattCert)) → PrattCert

mutual
  def prattSize : PrattCert → Nat
    | .small => 1
    | .pratt _ facs => 1 + prattFacsSize facs

  def prattFacsSize : List (Nat × Nat × PrattCert) → Nat
    | [] => 0
    | (_, _, rc) :: rest => prattSize rc + prattFacsSize rest
end

theorem prattSize_pos (c : PrattCert) : prattSize c ≥ 1 := by
  cases c with
  | small => decide
  | pratt _ facs => simp [prattSize]

theorem prattSize_mem_lt_facs {facs : List (Nat × Nat × PrattCert)} {r m : Nat} {rc : PrattCert}
    (hmem : (r, m, rc) ∈ facs) : prattSize rc ≤ prattFacsSize facs := by
  induction facs with
  | nil => cases hmem
  | cons hd rest ih =>
    rcases hd with ⟨r', m', rc'⟩
    simp only [prattFacsSize]
    rcases List.mem_cons.mp hmem with h1 | h2
    · cases h1; omega
    · have := ih h2; omega

theorem prattSize_mem_lt {a : Nat} {facs : List (Nat × Nat × PrattCert)} {r m : Nat} {rc : PrattCert}
    (hmem : (r, m, rc) ∈ facs) : prattSize rc < prattSize (.pratt a facs) := by
  have h1 := prattSize_mem_lt_facs hmem
  simp only [prattSize]
  omega

mutual
  def checkPratt (p : Nat) : PrattCert → Bool
    | .small => isPrimeBool p
    | .pratt a facs =>
      p ≥ 2 && a ≥ 1 && a < p && powMod a (p - 1) p == 1 &&
        checkPrattFacs p a facs 1 (p - 1)

  def checkPrattFacs (p a : Nat) : List (Nat × Nat × PrattCert) → Nat → Nat → Bool
    | [], prod, target => prod == target
    | (r, m, rc) :: rest, prod, target =>
      r ≥ 2 && m ≥ 1 && checkPratt r rc && powMod a (target / r) p != 1 &&
        checkPrattFacs p a rest (prod * r ^ m) target
end

def findMinOrderAux (a p cur : Nat) : Nat :=
  if cur ≥ p then p - 1
  else if a ^ cur % p == 1 then cur
  else findMinOrderAux a p (cur + 1)
termination_by p - cur

def minOrder (a p : Nat) : Nat := findMinOrderAux a p 1

theorem findMinOrderAux_spec {a p cur : Nat} (hp : p ≥ 2) (hcur : cur ≥ 1)
    (hper : a ^ (p - 1) % p = 1) :
    let k := findMinOrderAux a p cur
    (k ≥ cur ∨ k = p - 1) ∧ 1 ≤ k ∧ k ≤ p - 1 ∧ a ^ k % p = 1 ∧
      ∀ j, cur ≤ j → j < k → a ^ j % p ≠ 1 := by
  have hterm : ∀ d cur, cur ≥ 1 → p - cur ≤ d →
      let k := findMinOrderAux a p cur
      (k ≥ cur ∨ k = p - 1) ∧ 1 ≤ k ∧ k ≤ p - 1 ∧ a ^ k % p = 1 ∧
        ∀ j, cur ≤ j → j < k → a ^ j % p ≠ 1 := by
    intro d
    induction d with
    | zero =>
      intro cur hcur_pos hd
      have hge : cur ≥ p := by omega
      have heq : findMinOrderAux a p cur = p - 1 := by
        conv => lhs; unfold findMinOrderAux
        simp [hge]
      rw [heq]
      refine ⟨Or.inr rfl, by omega, Nat.le_refl _, hper, ?_⟩
      intro j hj1 hj2; omega
    | succ d ih =>
      intro cur hcur_pos hd
      by_cases hge : cur ≥ p
      · have heq : findMinOrderAux a p cur = p - 1 := by
          conv => lhs; unfold findMinOrderAux
          simp [hge]
        rw [heq]
        refine ⟨Or.inr rfl, by omega, Nat.le_refl _, hper, ?_⟩
        intro j hj1 hj2; omega
      · by_cases hhit : a ^ cur % p = 1
        · have heq : findMinOrderAux a p cur = cur := by
            conv => lhs; unfold findMinOrderAux
            simp [hge, hhit]
          rw [heq]
          refine ⟨Or.inl (Nat.le_refl _), hcur_pos, by omega, hhit, ?_⟩
          intro j hj1 hj2; omega
        · have heq : findMinOrderAux a p cur = findMinOrderAux a p (cur + 1) := by
            conv => lhs; unfold findMinOrderAux
            simp [hge, hhit]
          rw [heq]
          have ih_res := ih (cur + 1) (by omega) (by omega)
          rcases ih_res with ⟨h1, h2, h3, h4, h5⟩
          refine ⟨?_, h2, h3, h4, ?_⟩
          · rcases h1 with hle | heqp
            · exact Or.inl (by omega)
            · exact Or.inr heqp
          · intro j hj1 hj2
            by_cases hjc : j = cur
            · subst hjc; exact hhit
            · exact h5 j (by omega) hj2
  exact hterm (p - cur) cur hcur (Nat.le_refl _)

theorem minOrder_spec {a p : Nat} (hp : p ≥ 2) (hper : a ^ (p - 1) % p = 1) :
    1 ≤ minOrder a p ∧ minOrder a p ≤ p - 1 ∧ a ^ minOrder a p % p = 1 ∧
      ∀ j, 1 ≤ j → j < minOrder a p → a ^ j % p ≠ 1 := by
  have h := findMinOrderAux_spec hp (by decide : 1 ≥ 1) hper
  exact ⟨h.2.1, h.2.2.1, h.2.2.2.1, fun j hj1 hjk => h.2.2.2.2 j hj1 hjk⟩

theorem minOrder_dvd_of_pow_mod_one {a p n : Nat} (hp : p ≥ 2)
    (hper : a ^ (p - 1) % p = 1) (hn : a ^ n % p = 1) :
    minOrder a p ∣ n := by
  have hspec := minOrder_spec hp hper
  let k := minOrder a p
  have hk_pos : k > 0 := by omega
  have hr_mod : a ^ (n % k) % p = 1 := by
    have h := pow_mod_period a p k hk_pos hspec.2.2.1 n
    omega
  have hr_zero : n % k = 0 := by
    by_cases hr : n % k = 0
    · exact hr
    · exfalso
      have hr_lt : n % k < k := Nat.mod_lt n hk_pos
      exact hspec.2.2.2 (n % k) (by omega) hr_lt hr_mod
  exact Nat.dvd_of_mod_eq_zero hr_zero

theorem length_le_of_nodup_subset {α : Type} [DecidableEq α] {l₁ l₂ : List α}
    (hnodup : l₁.Nodup) (hsub : ∀ x, x ∈ l₁ → x ∈ l₂) : l₁.length ≤ l₂.length := by
  induction l₁ generalizing l₂ with
  | nil => simp
  | cons a t ih =>
    have hc := List.nodup_cons.mp hnodup
    have ha_mem : a ∈ l₂ := hsub a List.mem_cons_self
    have hlen_erase : (l₂.erase a).length + 1 = l₂.length := by
      have h := List.length_erase_of_mem ha_mem
      have hl2_pos : l₂.length ≥ 1 := by
        cases l₂ with
        | nil => cases ha_mem
        | cons _ _ => simp
      omega
    have ht_sub : ∀ x, x ∈ t → x ∈ l₂.erase a := by
      intro x hx
      have hne : x ≠ a := fun h => hc.1 (h ▸ hx)
      exact List.mem_erase_of_ne hne |>.mpr (hsub x (List.mem_cons_of_mem _ hx))
    have iht := ih hc.2 ht_sub
    simp only [List.length_cons]
    omega

theorem dvd_prime_of_dvd_pow {q r m : Nat} (hq : IsPrime q) (hr : IsPrime r) (hd : q ∣ r ^ m) :
    q = r := by
  induction m with
  | zero =>
    simp at hd
    have := hq.1; omega
  | succ k ih =>
    rw [Nat.pow_succ] at hd
    rcases hq.dvd_mul hd with h1 | h2
    · exact ih h1
    · rcases hr.2 q h2 with h1 | hqr
      · have := hq.1; omega
      · exact hqr

theorem checkPrattFacs_props (p a : Nat)
    (facs : List (Nat × Nat × PrattCert))
    (hf : ∀ r m rc, (r, m, rc) ∈ facs → checkPratt r rc = true → IsPrime r) :
    ∀ prod target, checkPrattFacs p a facs prod target = true →
      (∃ u, prod * u = target) ∧
      (∀ q, IsPrime q → q ∣ target → (q ∣ prod) ∨
        ∃ r m rc, (r, m, rc) ∈ facs ∧ IsPrime r ∧ q = r ∧ powMod a (target / r) p ≠ 1) := by
  induction facs with
  | nil =>
    intro prod target h
    unfold checkPrattFacs at h
    simp only [beq_iff_eq] at h
    refine ⟨⟨1, by omega⟩, ?_⟩
    intro q _ hqt
    left; rwa [h]
  | cons hd rest ih =>
    rcases hd with ⟨r, m, rc⟩
    intro prod target h
    unfold checkPrattFacs at h
    simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne] at h
    rcases h with ⟨⟨⟨⟨hr2, hm1⟩, hrc⟩, hpow⟩, hrest⟩
    have ihr := ih (fun r' m' rc' hmem hc => hf r' m' rc' (List.mem_cons_of_mem _ hmem) hc)
      (prod * r ^ m) target hrest
    rcases ihr with ⟨⟨u, hu⟩, hprimes⟩
    have hr_prime : IsPrime r := hf r m rc List.mem_cons_self hrc
    refine ⟨⟨r ^ m * u, by rw [← hu, Nat.mul_assoc]⟩, ?_⟩
    intro q hq hqt
    rcases hprimes q hq hqt with hq_prod_rm | ⟨r', m', rc', hmem', hr'p, hqr', hpow'⟩
    · rcases hq.dvd_mul hq_prod_rm with hqp | hqrm
      · exact Or.inl hqp
      · right
        exact ⟨r, m, rc, List.mem_cons_self, hr_prime, dvd_prime_of_dvd_pow hq hr_prime hqrm, hpow⟩
    · exact Or.inr ⟨r', m', rc', List.mem_cons_of_mem _ hmem', hr'p, hqr', hpow'⟩

theorem prime_of_minOrder_eq_pred {a p : Nat} (hp : p ≥ 2) (hper : a ^ (p - 1) % p = 1)
    (hord : minOrder a p = p - 1) : IsPrime p := by
  refine ⟨hp, ?_⟩
  intro d hd
  by_cases hd1 : d = 1
  · exact Or.inl hd1
  · by_cases hdp : d = p
    · exact Or.inr hdp
    · exfalso
      have hd0 : d ≠ 0 := by intro h0; subst h0; simp at hd; omega
      have hd2 : d ≥ 2 := by omega
      have hd_lt : d < p := Nat.lt_of_le_of_ne (Nat.le_of_dvd (by omega) hd) hdp
      let pows := (List.range (p - 1)).map (fun i => a ^ i % p)
      have hpows_nodup : pows.Nodup := by
        apply nodup_map_inj _ List.nodup_range
        intro i j hi hj heq
        rw [List.mem_range] at hi hj
        rcases Nat.lt_trichotomy i j with hij | rfl | hji
        · exfalso
          have hm1 : (a ^ i * a ^ (p - 1 - i)) % p = 1 := by
            rw [← Nat.pow_add]
            have : i + (p - 1 - i) = p - 1 := by omega
            rw [this, hper]
          have hm2 : (a ^ j * a ^ (p - 1 - i)) % p = a ^ (j - i) % p := by
            rw [← Nat.pow_add]
            have : j + (p - 1 - i) = (p - 1) + (j - i) := by omega
            rw [this, Nat.pow_add, Nat.mul_mod, hper, Nat.one_mul, Nat.mod_mod]
          have heq_mul : (a ^ i % p * (a ^ (p - 1 - i) % p)) % p =
              (a ^ j % p * (a ^ (p - 1 - i) % p)) % p := by rw [heq]
          rw [← Nat.mul_mod, ← Nat.mul_mod, hm1, hm2] at heq_mul
          have hspec := minOrder_spec hp hper
          exact hspec.2.2.2 (j - i) (by omega) (by omega) heq_mul.symm
        · rfl
        · exfalso
          have hm1 : (a ^ j * a ^ (p - 1 - j)) % p = 1 := by
            rw [← Nat.pow_add]
            have : j + (p - 1 - j) = p - 1 := by omega
            rw [this, hper]
          have hm2 : (a ^ i * a ^ (p - 1 - j)) % p = a ^ (i - j) % p := by
            rw [← Nat.pow_add]
            have : i + (p - 1 - j) = (p - 1) + (i - j) := by omega
            rw [this, Nat.pow_add, Nat.mul_mod, hper, Nat.one_mul, Nat.mod_mod]
          have heq_mul : (a ^ j % p * (a ^ (p - 1 - j) % p)) % p =
              (a ^ i % p * (a ^ (p - 1 - j) % p)) % p := by rw [heq]
          rw [← Nat.mul_mod, ← Nat.mul_mod, hm1, hm2] at heq_mul
          have hspec := minOrder_spec hp hper
          exact hspec.2.2.2 (i - j) (by omega) (by omega) heq_mul.symm
      let filt := (List.range p).filter (fun x => x != 0 && x != d)
      have hpows_sub : ∀ x, x ∈ pows → x ∈ filt := by
        intro x hx
        rcases List.mem_map.mp hx with ⟨i, hi, rfl⟩
        rw [List.mem_range] at hi
        rw [List.mem_filter, List.mem_range]
        refine ⟨Nat.mod_lt _ (by omega), ?_⟩
        have hm_one : (a ^ i * a ^ (p - 1 - i)) % p = 1 := by
          rw [← Nat.pow_add]
          have : i + (p - 1 - i) = p - 1 := by omega
          rw [this, hper]
        have hne0 : a ^ i % p ≠ 0 := by
          intro h0
          rw [Nat.mul_mod, h0, Nat.zero_mul] at hm_one
          simp at hm_one
        have hned : a ^ i % p ≠ d := by
          intro hxd
          have hd_mod : a ^ i % d = 0 := by
            have h1 := Nat.div_add_mod (a ^ i) p
            have hmod : a ^ i % d = (p * (a ^ i / p) + a ^ i % p) % d := congrArg (· % d) h1.symm
            rw [hxd] at hmod
            rcases hd with ⟨q, hq⟩
            rw [hq, Nat.mul_assoc, Nat.add_mod, Nat.mul_mod_right, Nat.zero_add, Nat.mod_self] at hmod
            exact hmod
          have hd_ai : d ∣ a ^ i := Nat.dvd_of_mod_eq_zero hd_mod
          have hd_mul : d ∣ a ^ i * a ^ (p - 1 - i) := Nat.dvd_trans hd_ai (Nat.dvd_mul_right _ _)
          have hd_mod1 : (a ^ i * a ^ (p - 1 - i)) % d = 0 := Nat.mod_eq_zero_of_dvd hd_mul
          have hdiv_d : (p * ((a ^ i * a ^ (p - 1 - i)) / p) + 1) % d = 0 := by
            have h1 := Nat.div_add_mod (a ^ i * a ^ (p - 1 - i)) p
            rw [hm_one] at h1
            rwa [h1]
          rcases hd with ⟨q, hq⟩
          rw [hq, Nat.mul_assoc, Nat.add_mod, Nat.mul_mod_right, Nat.zero_add, Nat.mod_mod] at hdiv_d
          have h1d : 1 % d = 0 := hdiv_d
          rw [Nat.mod_eq_of_lt (by omega)] at h1d
          omega
        simp [hne0, hned]
      have hlen := length_le_of_nodup_subset hpows_nodup hpows_sub
      have hpows_len : pows.length = p - 1 := by simp [pows]
      have h0_mem : 0 ∈ List.range p := List.mem_range.mpr (by omega)
      have hsub2 : ∀ x, x ∈ filt → x ∈ ((List.range p).erase 0).erase d := by
        intro x hx
        rw [List.mem_filter] at hx
        simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at hx
        exact List.mem_erase_of_ne hx.2.2 |>.mpr (List.mem_erase_of_ne hx.2.1 |>.mpr hx.1)
      have hnd_filt : filt.Nodup := nodup_filter _ List.nodup_range
      have hlen2 := length_le_of_nodup_subset hnd_filt hsub2
      have h1e : ((List.range p).erase 0).length = p - 1 := by
        rw [List.length_erase_of_mem h0_mem, List.length_range]
      have hd_e : d ∈ (List.range p).erase 0 :=
        List.mem_erase_of_ne (by omega) |>.mpr (List.mem_range.mpr hd_lt)
      have h2e : (((List.range p).erase 0).erase d).length = p - 2 := by
        rw [List.length_erase_of_mem hd_e, h1e]; omega
      omega

theorem isPrime_of_checkPratt_sz : ∀ (sz : Nat) (c : PrattCert) (p : Nat),
    prattSize c ≤ sz → checkPratt p c = true → IsPrime p := by
  intro sz
  induction sz with
  | zero =>
    intro c _ hsz _
    have := prattSize_pos c
    omega
  | succ sz ih =>
    intro c p hsz h
    match c with
    | .small =>
      unfold checkPratt at h
      exact isPrime_of_isPrimeBool h
    | .pratt a facs =>
      unfold checkPratt at h
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
      rcases h with ⟨⟨⟨⟨hp2, ha1⟩, hap⟩, hpow1⟩, hfacs⟩
      rw [powMod_eq] at hpow1
      have hfacs_res := checkPrattFacs_props p a facs
        (fun r m rc hmem hchk =>
          ih rc r (by have := prattSize_mem_lt (a := a) hmem; omega) hchk)
        1 (p - 1) hfacs
      let k := minOrder a p
      have hspec := minOrder_spec hp2 hpow1
      have hk_dvd : k ∣ p - 1 := minOrder_dvd_of_pow_mod_one hp2 hpow1 hpow1
      have hord_eq : k = p - 1 := by
        by_cases hklt : k < p - 1
        · exfalso
          have hk_pos : k > 0 := by omega
          rcases hk_dvd with ⟨t, ht⟩
          have ht2 : t ≥ 2 := by
            by_cases ht0 : t = 0
            · subst ht0; simp at ht; omega
            · by_cases ht1 : t = 1
              · subst ht1; omega
              · omega
          let q := minDiv t
          have hq_spec := minDiv_spec ht2
          have hqt : q ∣ t := hq_spec.2.1
          have hqp : q ∣ p - 1 := Nat.dvd_trans hqt ⟨k, by rw [Nat.mul_comm, ht]⟩
          rcases hfacs_res.2 q hq_spec.1 hqp with hq1 | ⟨r, m, rc, _, _, hqr, hpow_ne⟩
          · have := Nat.eq_one_of_dvd_one hq1
            have := hq_spec.1.1; omega
          · subst hqr
            rcases hqt with ⟨s, hs⟩
            have hdiv_q : (p - 1) / q = k * s := by
              have hq_pos : q > 0 := by have := hq_spec.1.1; omega
              have hmul_eq : p - 1 = q * (k * s) := by
                calc p - 1 = k * t := ht
                  _ = k * (q * s) := by rw [hs]
                  _ = q * (k * s) := by rw [Nat.mul_left_comm]
              rw [hmul_eq]
              exact Nat.mul_div_cancel_left (k * s) hq_pos
            have hk_div : k ∣ (p - 1) / q := ⟨s, hdiv_q⟩
            rcases hk_div with ⟨u, hu⟩
            have ha_mod : a ^ ((p - 1) / q) % p = 1 := by
              rw [hu, Nat.pow_mul, pow_mod_base]
              have h1 : a ^ k % p = 1 := hspec.2.2.1
              change (a ^ k % p) ^ u % p = 1
              rw [h1, Nat.one_pow, Nat.mod_eq_of_lt (by omega)]
            rw [powMod_eq] at hpow_ne
            exact hpow_ne ha_mod
        · have := hspec.2.1; omega
      exact prime_of_minOrder_eq_pred hp2 hpow1 hord_eq

theorem isPrime_of_checkPratt {p : Nat} {c : PrattCert} (h : checkPratt p c = true) :
    IsPrime p :=
  isPrime_of_checkPratt_sz (prattSize c) c p (Nat.le_refl _) h

-- ============================================================================
-- Section 2: Elementary Fermat's Little Theorem & Zero-Zsigmondy v_5 bound
-- ============================================================================

def listProd (l : List Nat) : Nat := l.foldl (· * ·) 1

theorem listProd_cons (x : Nat) (xs : List Nat) :
    listProd (x :: xs) = x * listProd xs := by
  unfold listProd
  simp only [List.foldl_cons, Nat.one_mul]
  exact foldl_mul_init id xs x

theorem listProd_erase {x : Nat} {l : List Nat} (hx : x ∈ l) :
    x * listProd (l.erase x) = listProd l := by
  induction l with
  | nil => cases hx
  | cons y ys ih =>
    rw [List.erase_cons]
    by_cases hyx : y == x
    · have heq : y = x := beq_iff_eq.mp hyx
      subst heq
      simp only [hyx, ↓reduceIte]
      rw [listProd_cons]
    · have hbf : (y == x) = false := by
        cases h : (y == x)
        · rfl
        · contradiction
      have hx_ys : x ∈ ys := by
        rcases List.mem_cons.mp hx with rfl | hys
        · simp at hyx
        · exact hys
      rw [hbf]
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [listProd_cons, listProd_cons, ← Nat.mul_assoc, Nat.mul_comm x y, Nat.mul_assoc, ih hx_ys]

theorem listProd_eq_of_nodup_subset_len {l₁ l₂ : List Nat}
    (hn1 : l₁.Nodup) (hn2 : l₂.Nodup) (hlen : l₁.length = l₂.length)
    (hsub : ∀ x, x ∈ l₁ → x ∈ l₂) : listProd l₁ = listProd l₂ := by
  induction l₁ generalizing l₂ with
  | nil =>
    cases l₂ with
    | nil => rfl
    | cons _ _ => simp at hlen
  | cons a t ih =>
    have hc := List.nodup_cons.mp hn1
    have ha2 : a ∈ l₂ := hsub a List.mem_cons_self
    have hn2_erase : (l₂.erase a).Nodup := hn2.erase a
    have hlen_e : t.length = (l₂.erase a).length := by
      rw [List.length_erase_of_mem ha2]
      simp only [List.length_cons] at hlen
      omega
    have ht_sub : ∀ x, x ∈ t → x ∈ l₂.erase a := by
      intro x hx
      have hne : x ≠ a := fun h => hc.1 (h ▸ hx)
      exact List.mem_erase_of_ne hne |>.mpr (hsub x (List.mem_cons_of_mem _ hx))
    have ih_res := ih hc.2 hn2_erase hlen_e ht_sub
    rw [listProd_cons, ih_res, listProd_erase ha2]

theorem listProd_map_mul_mod (a p : Nat) (l : List Nat) :
    listProd (l.map (fun x => (a * x) % p)) % p = (a ^ l.length * listProd l) % p := by
  induction l with
  | nil =>
    have h0 : listProd [] = 1 := rfl
    simp [h0]
  | cons x xs ih =>
    calc listProd ((x :: xs).map (fun x => (a * x) % p)) % p
        = ((a * x % p) * (listProd (xs.map (fun x => (a * x) % p)) % p)) % p := by
          rw [List.map_cons, listProd_cons, Nat.mul_mod, Nat.mod_mod]
      _ = ((a * x % p) * (a ^ xs.length * listProd xs % p)) % p := by rw [ih]
      _ = ((a * x) * (a ^ xs.length * listProd xs)) % p := by rw [← Nat.mul_mod]
      _ = (a ^ (x :: xs).length * listProd (x :: xs)) % p := by
          congr 1
          simp only [List.length_cons]
          rw [listProd_cons, Nat.pow_succ]
          simp only [Nat.mul_assoc, Nat.mul_left_comm]

theorem gcd_listProd_eq_one_of_lt {p : Nat} (hp : IsPrime p) :
    ∀ l : List Nat, (∀ x ∈ l, 1 ≤ x ∧ x < p) → Nat.gcd (listProd l) p = 1 := by
  intro l hl
  induction l with
  | nil =>
    have h0 : listProd [] = 1 := rfl
    rw [h0]; exact Nat.gcd_one_left p
  | cons x xs ih =>
    have hx := hl x List.mem_cons_self
    have hxs := ih (fun z hz => hl z (List.mem_cons_of_mem _ hz))
    rw [listProd_cons]
    have hcop_x : Nat.Coprime x p := by
      rcases hp.2 _ (Nat.gcd_dvd_right x p) with h1 | hpeq
      · exact h1
      · exfalso
        have hpx : p ∣ x := by rw [← hpeq]; exact Nat.gcd_dvd_left x p
        have := Nat.le_of_dvd (by omega) hpx
        omega
    exact Nat.Coprime.mul_left hcop_x hxs

/-- Fermat's Little Theorem: for prime `p` and `¬ (p ∣ a)`, `a ^ (p - 1) % p = 1`. -/
theorem fermat_little {p a : Nat} (hp : IsPrime p) (hndvd : ¬ (p ∣ a)) :
    a ^ (p - 1) % p = 1 := by
  have hp2 := hp.1
  let nz := (List.range (p - 1)).map (· + 1)
  let mapped := nz.map (fun x => (a * x) % p)
  have hnz_nodup : nz.Nodup := by
    apply nodup_map_inj _ List.nodup_range
    intro x y _ _ h; omega
  have hmap_nodup : mapped.Nodup := by
    apply nodup_map_inj _ hnz_nodup
    intro x y hx hy heq
    rcases List.mem_map.mp hx with ⟨x0, hx0, rfl⟩
    rcases List.mem_map.mp hy with ⟨y0, hy0, rfl⟩
    rw [List.mem_range] at hx0 hy0
    rcases Nat.lt_trichotomy (x0 + 1) (y0 + 1) with hlt | heqxy | hgt
    · exfalso
      have hle : a * (x0 + 1) ≤ a * (y0 + 1) := Nat.mul_le_mul_left a (by omega)
      have hdvd_diff : p ∣ a * ((y0 + 1) - (x0 + 1)) := by
        rw [Nat.mul_sub]
        exact mod_eq_imp_sub_dvd hle heq.symm
      rcases hp.dvd_mul hdvd_diff with hpa | hpdiff
      · exact hndvd hpa
      · have := Nat.le_of_dvd (by omega) hpdiff; omega
    · exact heqxy
    · exfalso
      have hle : a * (y0 + 1) ≤ a * (x0 + 1) := Nat.mul_le_mul_left a (by omega)
      have hdvd_diff : p ∣ a * ((x0 + 1) - (y0 + 1)) := by
        rw [Nat.mul_sub]
        exact mod_eq_imp_sub_dvd hle heq
      rcases hp.dvd_mul hdvd_diff with hpa | hpdiff
      · exact hndvd hpa
      · have := Nat.le_of_dvd (by omega) hpdiff; omega
  have hmap_sub : ∀ z, z ∈ mapped → z ∈ nz := by
    intro z hz
    rcases List.mem_map.mp hz with ⟨x, hx, rfl⟩
    rcases List.mem_map.mp hx with ⟨x0, hx0, rfl⟩
    rw [List.mem_range] at hx0
    have hne0 : (a * (x0 + 1)) % p ≠ 0 := by
      intro h0
      have hd : p ∣ a * (x0 + 1) := Nat.dvd_of_mod_eq_zero h0
      rcases hp.dvd_mul hd with hpa | hpx
      · exact hndvd hpa
      · have := Nat.le_of_dvd (by omega) hpx; omega
    have hltp : (a * (x0 + 1)) % p < p := Nat.mod_lt _ (by omega)
    exact List.mem_map.mpr ⟨(a * (x0 + 1)) % p - 1, List.mem_range.mpr (by omega), by omega⟩
  have hprod_eq : listProd mapped = listProd nz :=
    listProd_eq_of_nodup_subset_len hmap_nodup hnz_nodup (by simp [mapped]) hmap_sub
  have hmod_eq : listProd mapped % p = (a ^ (p - 1) * listProd nz) % p := by
    have hlen : nz.length = p - 1 := by simp [nz]
    rw [← hlen]
    exact listProd_map_mul_mod a p nz
  rw [hprod_eq] at hmod_eq
  have hcop : Nat.Coprime (listProd nz) p := by
    apply gcd_listProd_eq_one_of_lt hp nz
    intro x hx
    rcases List.mem_map.mp hx with ⟨x0, hx0, rfl⟩
    rw [List.mem_range] at hx0
    omega
  have ha1 : a ^ (p - 1) ≥ 1 := by
    apply Nat.pow_pos
    by_cases ha0 : a = 0
    · subst ha0; exfalso; exact hndvd (Nat.dvd_zero p)
    · exact Nat.pos_of_ne_zero ha0
  have hdvd : p ∣ (a ^ (p - 1) - 1) * listProd nz := by
    have hle : listProd nz ≤ a ^ (p - 1) * listProd nz := by
      calc listProd nz = 1 * listProd nz := (Nat.one_mul _).symm
        _ ≤ a ^ (p - 1) * listProd nz := Nat.mul_le_mul_right _ ha1
    rw [Nat.sub_mul, Nat.one_mul]
    exact mod_eq_imp_sub_dvd hle hmod_eq.symm
  have hcop_sym : Nat.Coprime p (listProd nz) := hcop.symm
  have hdvd_a : p ∣ a ^ (p - 1) - 1 := Nat.Coprime.dvd_of_dvd_mul_right hcop_sym hdvd
  rcases hdvd_a with ⟨t, ht⟩
  have h1 : a ^ (p - 1) = p * t + 1 := by omega
  rw [h1, Nat.add_mod, Nat.mul_mod_right, Nat.zero_add, Nat.mod_mod, Nat.mod_eq_of_lt hp2]

-- ============================================================================
-- Section 3: Fast geometric sum & Zero-Zsigmondy v_5 bound
-- ============================================================================

def sigmaPowFast (p e : Nat) : Nat := (p ^ (e + 1) - 1) / (p - 1)

theorem sigmaPowFast_eq {p e : Nat} (hp : IsPrime p) :
    sigmaPowFast p e = sigma (p ^ e) := by
  have hp2 := hp.1
  have hmul := sigma_prime_pow_mul_sub p e hp
  have hsub : p ^ (e + 1) - 1 = (p - 1) * sigma (p ^ e) := by omega
  unfold sigmaPowFast
  rw [hsub]
  exact Nat.mul_div_cancel_left (sigma (p ^ e)) (by omega)

theorem geom_sum_5 (u : Nat) :
    ((List.range 5).map (fun i => u ^ i)).sum = 1 + u + u ^ 2 + u ^ 3 + u ^ 4 := by
  have h5 : (List.range 5).map (fun i => u ^ i) = [u ^ 0, u ^ 1, u ^ 2, u ^ 3, u ^ 4] := rfl
  rw [h5]
  simp only [List.sum_cons, List.sum_nil, Nat.pow_zero, Nat.pow_one]
  omega

theorem sum5_mod25_of_mod5_eq1 {x : Nat} (hx : x % 5 = 1) :
    (1 + x + x ^ 2 + x ^ 3 + x ^ 4) % 25 = 5 := by
  have hchk : ((List.range 25).all (fun r => !(r % 5 == 1) || (1 + r + r ^ 2 + r ^ 3 + r ^ 4) % 25 == 5)) = true := by
    decide
  have hmem : x % 25 ∈ List.range 25 := List.mem_range.mpr (Nat.mod_lt x (by decide))
  have hb := List.all_eq_true.mp hchk (x % 25) hmem
  have hxr : (x % 25) % 5 = 1 := by omega
  have hx2 : (x ^ 2) % 25 = ((x % 25) ^ 2) % 25 := by rw [pow_mod_base]
  have hx3 : (x ^ 3) % 25 = ((x % 25) ^ 3) % 25 := by rw [pow_mod_base]
  have hx4 : (x ^ 4) % 25 = ((x % 25) ^ 4) % 25 := by rw [pow_mod_base]
  have hmod : (1 + x + x ^ 2 + x ^ 3 + x ^ 4) % 25 =
      (1 + x % 25 + (x % 25) ^ 2 + (x % 25) ^ 3 + (x % 25) ^ 4) % 25 := by
    rw [Nat.add_mod, Nat.add_mod (1 + x + x ^ 2) (x ^ 3), Nat.add_mod (1 + x) (x ^ 2),
      Nat.add_mod 1 x, hx2, hx3, hx4]
    conv => rhs; rw [Nat.add_mod, Nat.add_mod (1 + x % 25 + (x % 25) ^ 2) ((x % 25) ^ 3),
      Nat.add_mod (1 + x % 25) ((x % 25) ^ 2), Nat.add_mod 1 (x % 25)]
    simp only [Nat.mod_mod]
  simp only [hxr, beq_self_eq_true, Bool.not_true, Bool.false_or, beq_iff_eq] at hb
  omega

theorem sum5_mod3_ne0 {x : Nat} (hx : x % 3 ≠ 0) :
    (1 + x + x ^ 2 + x ^ 3 + x ^ 4) % 3 ≠ 0 := by
  have hx12 : x % 3 = 1 ∨ x % 3 = 2 := by omega
  have hx2 : (x ^ 2) % 3 = ((x % 3) ^ 2) % 3 := by rw [pow_mod_base]
  have hx3 : (x ^ 3) % 3 = ((x % 3) ^ 3) % 3 := by rw [pow_mod_base]
  have hx4 : (x ^ 4) % 3 = ((x % 3) ^ 4) % 3 := by rw [pow_mod_base]
  have hmod : (1 + x + x ^ 2 + x ^ 3 + x ^ 4) % 3 =
      (1 + x % 3 + (x % 3) ^ 2 + (x % 3) ^ 3 + (x % 3) ^ 4) % 3 := by
    rw [Nat.add_mod, Nat.add_mod (1 + x + x ^ 2) (x ^ 3), Nat.add_mod (1 + x) (x ^ 2),
      Nat.add_mod 1 x, hx2, hx3, hx4]
    conv => rhs; rw [Nat.add_mod, Nat.add_mod (1 + x % 3 + (x % 3) ^ 2) ((x % 3) ^ 3),
      Nat.add_mod (1 + x % 3) ((x % 3) ^ 2), Nat.add_mod 1 (x % 3)]
    simp only [Nat.mod_mod]
  rw [hmod]
  rcases hx12 with h | h <;> rw [h] <;> decide

theorem sigma_mul_sum5 {q t : Nat} (hq : IsPrime q) (ht : t ≥ 1) :
    sigma (q ^ (5 * t - 1)) = sigma (q ^ (t - 1)) * (1 + q ^ t + (q ^ t) ^ 2 + (q ^ t) ^ 3 + (q ^ t) ^ 4) := by
  have hq2 := hq.1
  have h1 := sigma_prime_pow_mul_sub q (5 * t - 1) hq
  have h2 := sigma_prime_pow_mul_sub q (t - 1) hq
  have he5 : (5 * t - 1) + 1 = 5 * t := by omega
  have het : (t - 1) + 1 = t := by omega
  rw [he5] at h1
  rw [het] at h2
  have hpow5 : q ^ (5 * t) = (q ^ t) ^ 5 := by rw [Nat.mul_comm 5 t, Nat.pow_mul]
  have hgeom := geom_sum_mul_sub (q ^ t) 4 (Nat.pow_pos (by omega))
  rw [geom_sum_5 (q ^ t)] at hgeom
  have h54 : (q ^ t) ^ (4 + 1) = (q ^ t) ^ 5 := rfl
  rw [h54] at hgeom
  have hmul : (q - 1) * sigma (q ^ (5 * t - 1)) =
      (q - 1) * (sigma (q ^ (t - 1)) * (1 + q ^ t + (q ^ t) ^ 2 + (q ^ t) ^ 3 + (q ^ t) ^ 4)) := by
    calc (q - 1) * sigma (q ^ (5 * t - 1))
        = q ^ (5 * t) - 1 := by omega
      _ = (q ^ t) ^ 5 - 1 := by rw [hpow5]
      _ = (q ^ t - 1) * (1 + q ^ t + (q ^ t) ^ 2 + (q ^ t) ^ 3 + (q ^ t) ^ 4) := by omega
      _ = ((q - 1) * sigma (q ^ (t - 1))) * (1 + q ^ t + (q ^ t) ^ 2 + (q ^ t) ^ 3 + (q ^ t) ^ 4) := by
          have : q ^ t - 1 = (q - 1) * sigma (q ^ (t - 1)) := by omega
          rw [this]
      _ = (q - 1) * (sigma (q ^ (t - 1)) * (1 + q ^ t + (q ^ t) ^ 2 + (q ^ t) ^ 3 + (q ^ t) ^ 4)) :=
          Nat.mul_assoc _ _ _
  exact Nat.eq_of_mul_eq_mul_left (by omega) hmul

theorem pow5_dvd_exp_of_dvd_sigma {q : Nat} (hq : IsPrime q) (hq5 : q % 5 = 1) :
    ∀ k e, 5 ^ k ∣ sigma (q ^ e) → 5 ^ k ∣ (e + 1) := by
  intro k
  induction k with
  | zero => intro e _; exact Nat.one_dvd _
  | succ k ih =>
    intro e hdvd
    have h5_dvd_pow : 5 ∣ 5 ^ (k + 1) := dvd_self_pow_pos (by omega)
    have h5_sig : 5 ∣ sigma (q ^ e) := Nat.dvd_trans h5_dvd_pow hdvd
    have hm := mod5_sigma_of_mod5_eq1 (e := e) hq hq5
    rcases h5_sig with ⟨s, hs⟩
    have h5_e1 : 5 ∣ (e + 1) := Nat.dvd_of_mod_eq_zero (by omega)
    rcases h5_e1 with ⟨t, ht⟩
    have ht1 : t ≥ 1 := by
      by_cases ht0 : t = 0
      · subst ht0; omega
      · omega
    have he_eq : e = 5 * t - 1 := by omega
    rw [he_eq] at hdvd
    rw [sigma_mul_sum5 hq ht1] at hdvd
    let A := 1 + q ^ t + (q ^ t) ^ 2 + (q ^ t) ^ 3 + (q ^ t) ^ 4
    have hqt5 : (q ^ t) % 5 = 1 := by rw [pow_mod_base, hq5, Nat.one_pow]
    have hA25 : A % 25 = 5 := sum5_mod25_of_mod5_eq1 hqt5
    have h5k_sig : 5 ^ k ∣ sigma (q ^ (t - 1)) := by
      have hA_mul : 5 ^ (k + 1) ∣ sigma (q ^ (t - 1)) * (5 * (A / 5)) := by
        have hAeq : A = 5 * (A / 5) := (Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero (by omega))).symm
        rwa [← hAeq]
      have hcop : Nat.Coprime (5 ^ (k + 1)) (A / 5) := by
        have h5_not : ¬ (5 ∣ A / 5) := by omega
        have hgcd_5 : Nat.gcd 5 (A / 5) = 1 := by
          rcases prime_five.2 _ (Nat.gcd_dvd_left 5 (A / 5)) with h1 | h5eq
          · exact h1
          · exfalso; apply h5_not
            have hd := Nat.gcd_dvd_right 5 (A / 5)
            rw [h5eq] at hd
            exact hd
        exact Nat.Coprime.pow_left (k + 1) hgcd_5
      have h5k1_mul : 5 ^ (k + 1) ∣ (5 * sigma (q ^ (t - 1))) * (A / 5) := by
        calc 5 ^ (k + 1) ∣ sigma (q ^ (t - 1)) * (5 * (A / 5)) := hA_mul
          _ = (5 * sigma (q ^ (t - 1))) * (A / 5) := by
              rw [← Nat.mul_assoc, Nat.mul_comm (sigma (q ^ (t - 1))) 5]
      have h5k1_s : 5 ^ (k + 1) ∣ 5 * sigma (q ^ (t - 1)) := Nat.Coprime.dvd_of_dvd_mul_right hcop h5k1_mul
      rw [Nat.pow_succ, Nat.mul_comm (5 ^ k) 5] at h5k1_s
      exact Nat.dvd_of_mul_dvd_mul_left (by decide) h5k1_s
    have iht := ih (t - 1) h5k_sig
    have ht_eq : (t - 1) + 1 = t := by omega
    rw [ht_eq] at iht
    rcases iht with ⟨u, hu⟩
    refine ⟨u, ?_⟩
    calc e + 1 = 5 * t := ht
      _ = 5 * (5 ^ k * u) := by rw [hu]
      _ = 5 ^ (k + 1) * u := by rw [← Nat.mul_assoc, Nat.pow_succ, Nat.mul_comm (5 ^ k) 5]

theorem geom5_dvd_sigma_of_pow5_dvd {q e j k : Nat} (hq : IsPrime q)
    (hk_dvd : 5 ^ k ∣ (e + 1)) (hj : 1 ≤ j) (hjk : j ≤ k) :
    let y := q ^ (5 ^ (j - 1))
    (1 + y + y ^ 2 + y ^ 3 + y ^ 4) ∣ sigma (q ^ e) := by
  intro y
  have hq2 := hq.1
  have h5j_dvd : 5 ^ j ∣ (e + 1) := Nat.dvd_trans (Nat.pow_dvd_pow 5 hjk) hk_dvd
  have hj_eq : 5 ^ j = 5 * 5 ^ (j - 1) := by
    have : j = (j - 1) + 1 := by omega
    conv => lhs; rw [this, Nat.pow_succ, Nat.mul_comm]
  have hy_pos : y ≥ 1 := Nat.pow_pos (by omega)
  have hgeom := geom_sum_mul_sub y 4 hy_pos
  rw [geom_sum_5 y] at hgeom
  have hy5 : y ^ 5 = q ^ (5 ^ j) := by
    change (q ^ (5 ^ (j - 1))) ^ 5 = q ^ (5 ^ j)
    rw [← Nat.pow_mul, Nat.mul_comm (5 ^ (j - 1)) 5, ← hj_eq]
  have hq_div := pow_sub_one_dvd_of_dvd (x := q) (by omega) h5j_dvd
  have hmul_s := sigma_prime_pow_mul_sub q e hq
  have hy_sub : (y - 1) * (1 + y + y ^ 2 + y ^ 3 + y ^ 4) ∣ (q - 1) * sigma (q ^ e) := by
    have hs1 : (y - 1) * (1 + y + y ^ 2 + y ^ 3 + y ^ 4) = q ^ (5 ^ j) - 1 := by rw [← hy5]; exact Nat.eq_sub_of_add_eq hgeom
    have hs2 : (q - 1) * sigma (q ^ e) = q ^ (e + 1) - 1 := Nat.eq_sub_of_add_eq hmul_s
    rw [hs1, hs2]
    exact hq_div
  have hqm1_dvd_ym1 : (q - 1) ∣ (y - 1) := by
    have hpow1 : 1 ∣ 5 ^ (j - 1) := Nat.one_dvd _
    have h := pow_sub_one_dvd_of_dvd (x := q) (by omega) hpow1
    simpa [Nat.pow_one] using h
  rcases hqm1_dvd_ym1 with ⟨c, hc⟩
  have hmul2 : ((q - 1) * c) * (1 + y + y ^ 2 + y ^ 3 + y ^ 4) ∣ (q - 1) * sigma (q ^ e) := by
    rwa [← hc]
  rw [Nat.mul_assoc] at hmul2
  have hc_dvd := Nat.dvd_of_mul_dvd_mul_left (by omega : q - 1 > 0) hmul2
  exact Nat.dvd_trans (Nat.dvd_mul_left _ c) hc_dvd

/-- Elementary Zero-Zsigmondy `v_5` bound: for every prime `q ≡ 1 (mod 5)` dividing a friend `N`,
    `vp 5 (sigma (q ^ vp q N))` is at most the number of primes `r ∈ factorList N` with `r ≠ 5 ∧ r % 5 = 1`
    other than `q` (`c5 - 1`). Summing yields `vp 5 N - 1 ≤ c5 * (c5 - 1)`. -/
theorem friend_v5_le_c5_sub1 {N q : Nat} (hN : IsFriendOf10 N)
    (hq : IsPrime q) (hqN : q ∣ N) (hq5 : q % 5 = 1) :
    let c5 := ((factorList N).filter (fun pe => pe.1 != 5 && pe.1 % 5 == 1)).length
    vp 5 (sigma (q ^ vp q N)) ≤ c5 - 1 := by
  intro c5
  let e := vp q N
  let k := vp 5 (sigma (q ^ e))
  have hq2 := hq.1
  have hq_ge5 := friend_least_prime_five hN hq hqN
  have hq_ne5 : q ≠ 5 := by omega
  have hvp_q := vp_pow_dvd q N hq2 hN.1
  have hsig_dvd_N : sigma (q ^ e) ∣ sigma N := by
    let m := N / q ^ e
    have hm : q ^ e * m = N := Nat.mul_div_cancel' hvp_q.1
    have hcop : Nat.gcd q m = 1 := by
      rcases hq.2 _ (Nat.gcd_dvd_left q m) with h1 | hqeq
      · exact h1
      · exfalso; apply hvp_q.2; change q ∣ m; rw [← hqeq]; exact Nat.gcd_dvd_right q m
    have hcop_e := Nat.Coprime.pow_left e hcop
    refine ⟨sigma m, ?_⟩
    calc sigma N = sigma (q ^ e * m) := by rw [hm]
      _ = sigma (q ^ e) * sigma m := sigma_mul_coprime (q ^ e) m hcop_e
  have hsig_9N : sigma (q ^ e) ∣ 9 * N :=
    Nat.dvd_trans hsig_dvd_N ⟨5, by rw [Nat.mul_comm (sigma N) 5]; exact hN.2.2.symm⟩
  have hsig_pos : sigma (q ^ e) > 0 := by
    rw [sigma_prime_pow q e hq]
    have hm1 : 1 ∈ (List.range (e + 1)).map (fun i => q ^ i) :=
      List.mem_map.mpr ⟨0, List.mem_range.mpr (Nat.zero_lt_succ e), Nat.pow_zero q⟩
    exact Nat.lt_of_lt_of_le (by decide : 0 < 1) (le_sum_of_mem hm1)
  have h5k_sig : 5 ^ k ∣ sigma (q ^ e) := (vp_pow_dvd 5 (sigma (q ^ e)) (by decide) hsig_pos).1
  have h5k_e1 : 5 ^ k ∣ (e + 1) := pow5_dvd_exp_of_dvd_sigma hq hq5 k e h5k_sig
  let witness : Nat → Nat := fun j =>
    let y := q ^ (5 ^ (j - 1))
    minDiv ((1 + y + y ^ 2 + y ^ 3 + y ^ 4) / 5)
  have hwit_prop : ∀ j, 1 ≤ j → j ≤ k →
      let r := witness j
      IsPrime r ∧ r ∣ N ∧ r ≠ 5 ∧ r ≠ q ∧ r % 5 = 1 ∧
        q ^ (5 ^ j) % r = 1 ∧ q ^ (5 ^ (j - 1)) % r ≠ 1 := by
    intro j hj1 hjk
    let y := q ^ (5 ^ (j - 1))
    let B := 1 + y + y ^ 2 + y ^ 3 + y ^ 4
    have hB_dvd : B ∣ sigma (q ^ e) := geom5_dvd_sigma_of_pow5_dvd hq h5k_e1 hj1 hjk
    have hy_mod5 : y % 5 = 1 := by
      change q ^ (5 ^ (j - 1)) % 5 = 1
      rw [pow_mod_base, hq5, Nat.one_pow]
    have hB25 : B % 25 = 5 := sum5_mod25_of_mod5_eq1 hy_mod5
    have hy_ge6 : y ≥ 6 := by
      have hy_ge_q : y ≥ q := by
        have hpow1 : 5 ^ (j - 1) ≥ 1 := Nat.pow_pos (by decide)
        calc q = q ^ 1 := (Nat.pow_one q).symm
          _ ≤ q ^ (5 ^ (j - 1)) := Nat.pow_le_pow_right (by omega) hpow1
      omega
    have hB_gt10 : B / 5 ≥ 2 := by
      have hy2 : y ^ 2 ≥ 6 ^ 2 := Nat.pow_le_pow_left hy_ge6 2
      have hB_ge : y ^ 2 ≤ B := by
        change y ^ 2 ≤ 1 + y + y ^ 2 + y ^ 3 + y ^ 4
        omega
      omega
    have hmin := minDiv_spec hB_gt10
    let r := minDiv (B / 5)
    have hr_prime : IsPrime r := hmin.1
    have hB_5 : B = (B / 5) * 5 := by
      rw [Nat.mul_comm]
      exact (Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero (by omega))).symm
    have hr_B5 : r ∣ B / 5 := hmin.2.1
    have hr_B : r ∣ B := Nat.dvd_trans hr_B5 ⟨5, hB_5⟩
    have hr_ne5 : r ≠ 5 := by
      intro hr5
      have h5_B5 : 5 ∣ B / 5 := by
        have hd := hmin.2.1
        change r ∣ B / 5 at hd
        rw [hr5] at hd
        exact hd
      omega
    have hr_ne3 : r ≠ 3 := by
      intro hr3
      have h3B : 3 ∣ B := by rw [← hr3]; exact hr_B
      have h3_not_y : y % 3 ≠ 0 := by
        intro h0
        have h3y : 3 ∣ y := Nat.dvd_of_mod_eq_zero h0
        have h3q : 3 = q := dvd_prime_of_dvd_pow prime_three hq h3y
        exact friend_not_div_three hN (h3q ▸ hqN)
      have hmod3 := sum5_mod3_ne0 h3_not_y
      rcases h3B with ⟨t, ht⟩
      omega
    have hr_9N : r ∣ 9 * N := Nat.dvd_trans hr_B (Nat.dvd_trans hB_dvd hsig_9N)
    have hcop_r9 : Nat.Coprime r 9 := by
      have h9 : (9 : Nat) = 3 * 3 := by decide
      have hcop_r3 : Nat.Coprime r 3 := by
        rcases prime_three.2 _ (Nat.gcd_dvd_right r 3) with h1 | h3eq
        · exact h1
        · exfalso
          have h3r : 3 ∣ r := by rw [← h3eq]; exact Nat.gcd_dvd_left r 3
          rcases hr_prime.2 3 h3r with h1 | hr3
          · omega
          · exact hr_ne3 hr3.symm
      rw [h9]; exact Nat.Coprime.mul_right hcop_r3 hcop_r3
    have hr_N : r ∣ N := Nat.Coprime.dvd_of_dvd_mul_left hcop_r9 hr_9N
    have hy5_mod : y ^ 5 % r = 1 := by
      have hgeom := geom_sum_mul_sub y 4 (by omega)
      rw [geom_sum_5 y] at hgeom
      rcases hr_B with ⟨t, ht⟩
      have hBt : B = r * t := ht
      change (y - 1) * B + 1 = y ^ (4 + 1) at hgeom
      rw [hBt] at hgeom
      have hr2 := hr_prime.1
      calc y ^ 5 % r = ((y - 1) * (r * t) + 1) % r := by rw [hgeom]
        _ = (r * ((y - 1) * t) + 1) % r := by rw [← Nat.mul_assoc, Nat.mul_comm (y - 1) r, Nat.mul_assoc]
        _ = 1 := by rw [Nat.add_mod, Nat.mul_mod_right, Nat.zero_add, Nat.mod_mod, Nat.mod_eq_of_lt hr2]
    have hq5j_mod : q ^ (5 ^ j) % r = 1 := by
      have hj_eq : 5 ^ j = 5 * 5 ^ (j - 1) := by
        have : j = (j - 1) + 1 := by omega
        conv => lhs; rw [this, Nat.pow_succ, Nat.mul_comm]
      rw [hj_eq, Nat.mul_comm 5 _, Nat.pow_mul]
      exact hy5_mod
    have hy_ne1 : y % r ≠ 1 := by
      intro hy1
      have hy2 : (y ^ 2) % r = 1 % r := by
        rw [Nat.pow_two, Nat.mul_mod, hy1, Nat.one_mul]
      have hy3 : (y ^ 3) % r = 1 % r := by
        rw [Nat.pow_succ, Nat.mul_mod, hy2, hy1, Nat.mul_one, Nat.mod_mod]
      have hy4 : (y ^ 4) % r = 1 % r := by
        rw [Nat.pow_succ, Nat.mul_mod, hy3, hy1, Nat.mul_one, Nat.mod_mod]
      have hB_mod : B % r = 5 % r := by
        change (1 + y + y ^ 2 + y ^ 3 + y ^ 4) % r = 5 % r
        rw [Nat.add_mod, Nat.add_mod (1 + y + y ^ 2) (y ^ 3), Nat.add_mod (1 + y) (y ^ 2),
          Nat.add_mod 1 y, hy1, hy2, hy3, hy4]
        have hr2 := hr_prime.1
        have h1r : 1 % r = 1 := Nat.mod_eq_of_lt hr2
        simp [h1r]
      rcases hr_B with ⟨t, ht⟩
      have h0 : B % r = 0 := Nat.mod_eq_zero_of_dvd ⟨t, ht⟩
      rw [h0] at hB_mod
      have hr5 : r ∣ 5 := Nat.dvd_of_mod_eq_zero hB_mod.symm
      rcases prime_five.2 r hr5 with h1 | hreq
      · have := hr_prime.1; omega
      · exact hr_ne5 hreq
    have hr_neq : r ≠ q := by
      intro hrq
      have hpow_pos : 5 ^ j ≥ 1 := Nat.pow_pos (by decide)
      have hqr : r ∣ q ^ (5 ^ j) := by rw [hrq]; exact dvd_self_pow_pos hpow_pos
      rcases hqr with ⟨t, ht⟩
      rw [ht, Nat.mul_mod_right] at hq5j_mod
      omega
    have h_not_r_q : ¬ (r ∣ q) := by
      intro h
      rcases hq.2 r h with h1 | hqr
      · have := hr_prime.1; omega
      · exact hr_neq hqr
    have hfermat : q ^ (r - 1) % r = 1 := fermat_little hr_prime h_not_r_q
    have hord_dvd : minOrder q r ∣ 5 ^ j := minOrder_dvd_of_pow_mod_one hr_prime.1 hfermat hq5j_mod
    have hord_dvd_r1 : minOrder q r ∣ r - 1 := minOrder_dvd_of_pow_mod_one hr_prime.1 hfermat hfermat
    have h5_ord : 5 ∣ minOrder q r := by
      have hspec := minOrder_spec hr_prime.1 hfermat
      have hord_gt1 : minOrder q r > 1 := by
        by_cases hm1 : minOrder q r = 1
        · exfalso
          have hq1 : q ^ 1 % r = 1 := by
            conv => lhs; arg 1; arg 2; rw [← hm1]
            exact hspec.2.2.1
          have hy_one : y % r = 1 := by
            change q ^ (5 ^ (j - 1)) % r = 1
            rw [pow_mod_period q r 1 (by decide) hq1 (5 ^ (j - 1)), Nat.mod_one, Nat.pow_zero,
              Nat.mod_eq_of_lt (by have := hr_prime.1; omega)]
          exact hy_ne1 hy_one
        · have := hspec.1; omega
      let f5 := minDiv (minOrder q r)
      have hf5 := minDiv_spec hord_gt1
      have hf5_dvd : f5 ∣ 5 ^ j := Nat.dvd_trans hf5.2.1 hord_dvd
      have hf5_eq : f5 = 5 := dvd_prime_of_dvd_pow hf5.1 prime_five hf5_dvd
      rw [← hf5_eq]; exact hf5.2.1
    have hr_mod5 : r % 5 = 1 := by
      have h5_r1 : 5 ∣ r - 1 := Nat.dvd_trans h5_ord hord_dvd_r1
      have hr2 := hr_prime.1
      omega
    exact ⟨hr_prime, hr_N, hr_ne5, hr_neq, hr_mod5, hq5j_mod, hy_ne1⟩
  have h_inj : ∀ j₁ j₂, 1 ≤ j₁ → j₁ ≤ k → 1 ≤ j₂ → j₂ ≤ k → witness j₁ = witness j₂ → j₁ = j₂ := by
    intro j₁ j₂ hj1a hj1b hj2a hj2b heq
    rcases Nat.lt_trichotomy j₁ j₂ with hlt | rfl | hgt
    · exfalso
      have hw1 := hwit_prop j₁ hj1a hj1b
      have hw2 := hwit_prop j₂ hj2a hj2b
      rw [heq] at hw1
      have hdiv_exp : 5 ^ j₁ ∣ 5 ^ (j₂ - 1) := Nat.pow_dvd_pow 5 (by omega)
      rcases hdiv_exp with ⟨u, hu⟩
      have hmod1 : q ^ (5 ^ (j₂ - 1)) % witness j₂ = 1 := by
        rw [hu, Nat.pow_mul, pow_mod_base]
        have h1 : q ^ (5 ^ j₁) % witness j₂ = 1 := hw1.2.2.2.2.2.1
        change (q ^ (5 ^ j₁) % witness j₂) ^ u % witness j₂ = 1
        rw [h1, Nat.one_pow, Nat.mod_eq_of_lt (by have := hw2.1.1; omega)]
      exact hw2.2.2.2.2.2.2 hmod1
    · rfl
    · exfalso
      have hw1 := hwit_prop j₁ hj1a hj1b
      have hw2 := hwit_prop j₂ hj2a hj2b
      rw [← heq] at hw2
      have hdiv_exp : 5 ^ j₂ ∣ 5 ^ (j₁ - 1) := Nat.pow_dvd_pow 5 (by omega)
      rcases hdiv_exp with ⟨u, hu⟩
      have hmod1 : q ^ (5 ^ (j₁ - 1)) % witness j₁ = 1 := by
        rw [hu, Nat.pow_mul, pow_mod_base]
        have h1 : q ^ (5 ^ j₂) % witness j₁ = 1 := hw2.2.2.2.2.2.1
        change (q ^ (5 ^ j₂) % witness j₁) ^ u % witness j₁ = 1
        rw [h1, Nat.one_pow, Nat.mod_eq_of_lt (by have := hw1.1.1; omega)]
      exact hw1.2.2.2.2.2.2 hmod1
  let js := (List.range k).map (· + 1)
  let wits := js.map (fun j => (witness j, vp (witness j) N))
  have hjs_nodup : js.Nodup := by
    apply nodup_map_inj _ List.nodup_range
    intro x y _ _ h; omega
  have hwits_nodup : wits.Nodup := by
    apply nodup_map_inj _ hjs_nodup
    intro j₁ j₂ hj₁ hj₂ heq
    rcases List.mem_map.mp hj₁ with ⟨a, ha, rfl⟩
    rcases List.mem_map.mp hj₂ with ⟨b, hb, rfl⟩
    rw [List.mem_range] at ha hb
    have hfst : witness (a + 1) = witness (b + 1) := congrArg Prod.fst heq
    exact h_inj (a + 1) (b + 1) (by omega) (by omega) (by omega) (by omega) hfst
  have hprops := factorList_props N hN.1
  let L := (factorList N).filter (fun pe => pe.1 != 5 && pe.1 % 5 == 1)
  have hq_in_L : (q, vp q N) ∈ L := by
    rw [List.mem_filter]
    refine ⟨hprops.2.2.2.2 q hq hqN, ?_⟩
    simp [hq_ne5, hq5]
  have hwits_sub : ∀ pe, pe ∈ wits → pe ∈ L.erase (q, vp q N) := by
    intro pe hpe
    rcases List.mem_map.mp hpe with ⟨j, hj, rfl⟩
    rcases List.mem_map.mp hj with ⟨j0, hj0, rfl⟩
    rw [List.mem_range] at hj0
    have hw := hwit_prop (j0 + 1) (by omega) (by omega)
    have hne : (witness (j0 + 1), vp (witness (j0 + 1)) N) ≠ (q, vp q N) := by
      intro heq
      exact hw.2.2.2.1 (congrArg Prod.fst heq)
    rw [List.mem_erase_of_ne hne, List.mem_filter]
    refine ⟨hprops.2.2.2.2 _ hw.1 hw.2.1, ?_⟩
    simp [hw.2.2.1, hw.2.2.2.2.1]
  have hlen := length_le_of_nodup_subset hwits_nodup hwits_sub
  have hwits_len : wits.length = k := by simp [wits, js]
  have hL_len : (L.erase (q, vp q N)).length = c5 - 1 := by
    rw [List.length_erase_of_mem hq_in_L]
  change k ≤ c5 - 1
  omega

theorem sum_vp5_le_of_factorList {N : Nat} (hN : IsFriendOf10 N)
    (l : List (Nat × Nat))
    (hsub : ∀ pe ∈ l, pe ∈ factorList N) :
    let L := (factorList N).filter (fun pe => pe.1 != 5 && pe.1 % 5 == 1)
    let c5 := L.length
    (l.map (fun pe => if pe.1 != 5 then vp 5 (sigma (pe.1 ^ pe.2)) else 0)).sum ≤
      ((l.filter (fun pe => pe.1 != 5 && pe.1 % 5 == 1)).length) * (c5 - 1) := by
  intro L c5
  induction l with
  | nil => simp
  | cons pe xs ih =>
    have hpe := hsub pe List.mem_cons_self
    have ih_res := ih (fun z hz => hsub z (List.mem_cons_of_mem _ hz))
    have hprops := factorList_props N hN.1
    have hps := hprops.2.2.1 pe hpe
    have heven := friend_factor_even hN hpe
    have hpe_dvd : pe.1 ∣ N := Nat.dvd_trans (dvd_self_pow_pos hps.2.1) hps.2.2.1
    simp only [List.map_cons, List.sum_cons, List.filter_cons]
    by_cases h5 : pe.1 = 5
    · have hb : (pe.1 != 5) = false := by simp [h5]
      simp only [hb, Bool.false_and, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
      exact ih_res
    · have hb : (pe.1 != 5) = true := by simp [h5]
      by_cases hm1 : pe.1 % 5 = 1
      · have hb2 : (pe.1 % 5 == 1) = true := by simp [hm1]
        have hle := friend_v5_le_c5_sub1 hN hps.1 hpe_dvd hm1
        have he_vp : pe.2 = vp pe.1 N := hps.2.2.2
        have hterm : vp 5 (sigma (pe.1 ^ pe.2)) ≤ c5 - 1 := by rwa [he_vp]
        simp only [hb, hb2, Bool.true_and, ↓reduceIte, List.length_cons]
        have hmul : ((List.filter (fun pe => pe.fst != 5 && pe.fst % 5 == 1) xs).length + 1) * (c5 - 1) =
            (List.filter (fun pe => pe.fst != 5 && pe.fst % 5 == 1) xs).length * (c5 - 1) + (c5 - 1) := by
          rw [Nat.add_mul, Nat.one_mul]
        omega
      · have hb2 : (pe.1 % 5 == 1) = false := by simp [hm1]
        have hne0 : pe.1 % 5 ≠ 0 := by
          intro h0
          have h5p : 5 ∣ pe.1 := Nat.dvd_of_mod_eq_zero h0
          rcases hps.1.2 5 h5p with h1 | h5eq
          · have := hps.1.1; omega
          · exact h5 h5eq.symm
        have hndvd5 : ¬ (5 ∣ sigma (pe.1 ^ pe.2)) := by
          have he2 : pe.2 = 2 * (pe.2 / 2) := by omega
          rw [he2]
          exact not_dvd_sigma_of_mod5_ne1 hps.1 hne0 hm1
        have hsig_pos : sigma (pe.1 ^ pe.2) > 0 := by
          rw [sigma_prime_pow pe.1 pe.2 hps.1]
          have hm : 1 ∈ (List.range (pe.2 + 1)).map (fun i => pe.1 ^ i) :=
            List.mem_map.mpr ⟨0, List.mem_range.mpr (Nat.zero_lt_succ _), Nat.pow_zero _⟩
          exact Nat.lt_of_lt_of_le (by decide : 0 < 1) (le_sum_of_mem hm)
        have hvp0 : vp 5 (sigma (pe.1 ^ pe.2)) = 0 :=
          (vp_unique prime_five hsig_pos (by simp) (by simp [hndvd5])).symm
        simp only [hb, hb2, Bool.and_false, Bool.false_eq_true, ↓reduceIte, hvp0, Nat.zero_add]
        exact ih_res

theorem vp_sigma_friend_five_bound {N : Nat} (hN : IsFriendOf10 N) :
    let L := (factorList N).filter (fun pe => pe.1 != 5 && pe.1 % 5 == 1)
    let c5 := L.length
    vp 5 N - 1 ≤ c5 * (c5 - 1) ∧ c5 ≤ (factorList N).length - 1 := by
  intro L c5
  have hprops := factorList_props N hN.1
  have h5_dvd : 5 ∣ N := friend_div_five hN
  have h5_mem : (5, vp 5 N) ∈ factorList N := hprops.2.2.2.2 5 prime_five h5_dvd
  have hc5_le : c5 ≤ (factorList N).length - 1 := by
    have hL_sub : ∀ pe, pe ∈ L → pe ∈ (factorList N).erase (5, vp 5 N) := by
      intro pe hpe
      rw [List.mem_filter] at hpe
      simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at hpe
      have hne : pe ≠ (5, vp 5 N) := fun h => hpe.2.1 (congrArg Prod.fst h)
      exact List.mem_erase_of_ne hne |>.mpr hpe.1
    have hL_nodup : L.Nodup := nodup_filter_pairs _ (nodup_of_pairwise_fst_lt hprops.2.2.2.1)
    have hlen := length_le_of_nodup_subset hL_nodup hL_sub
    rw [List.length_erase_of_mem h5_mem] at hlen
    exact hlen
  have hsig_pos : sigma N > 0 := by
    have heq := hN.2.2
    have h5pos := hN.1
    omega
  have hvp_eq : 1 + vp 5 (sigma N) = vp 5 N := by
    have h1 : vp 5 (5 * sigma N) = vp 5 (9 * N) := congrArg (vp 5) hN.2.2
    rw [vp_mul prime_five (by decide) hsig_pos, vp_mul prime_five (by decide) hN.1] at h1
    have hv55 : vp 5 5 = 1 := (vp_unique prime_five (by decide) (by decide) (by decide)).symm
    have hv59 : vp 5 9 = 0 := (vp_unique prime_five (by decide) (by decide) (by decide)).symm
    omega
  have hvp_prod : ∀ l : List (Nat × Nat), (∀ pe ∈ l, IsPrime pe.1 ∧ pe.2 ≥ 1) →
      vp 5 (listProdSigma l) = (l.map (fun pe => vp 5 (sigma (pe.1 ^ pe.2)))).sum := by
    intro l hl
    induction l with
    | nil =>
      have hs : listProdSigma [] = 1 := by decide
      have hv51 : vp 5 1 = 0 := (vp_unique prime_five (by decide) (by decide) (by decide)).symm
      rw [hs, hv51]; simp
    | cons pe xs ih =>
      have hpe := hl pe List.mem_cons_self
      have hsig_pe : sigma (pe.1 ^ pe.2) > 0 := by
        rw [sigma_prime_pow pe.1 pe.2 hpe.1]
        have hm : 1 ∈ (List.range (pe.2 + 1)).map (fun i => pe.1 ^ i) :=
          List.mem_map.mpr ⟨0, List.mem_range.mpr (Nat.zero_lt_succ _), Nat.pow_zero _⟩
        exact Nat.lt_of_lt_of_le (by decide : 0 < 1) (le_sum_of_mem hm)
      have hxs_pos : listProdSigma xs > 0 := by
        have hgen : ∀ ys : List (Nat × Nat), (∀ z ∈ ys, IsPrime z.1 ∧ z.2 ≥ 1) → listProdSigma ys > 0 := by
          intro ys hys
          induction ys with
          | nil => decide
          | cons y ys' ihy =>
            rw [listProdSigma_cons]
            have hy := hys y List.mem_cons_self
            have hsy : sigma (y.1 ^ y.2) > 0 := by
              rw [sigma_prime_pow y.1 y.2 hy.1]
              have hm : 1 ∈ (List.range (y.2 + 1)).map (fun i => y.1 ^ i) :=
                List.mem_map.mpr ⟨0, List.mem_range.mpr (Nat.zero_lt_succ _), Nat.pow_zero _⟩
              exact Nat.lt_of_lt_of_le (by decide : 0 < 1) (le_sum_of_mem hm)
            exact Nat.mul_pos hsy (ihy (fun z hz => hys z (List.mem_cons_of_mem _ hz)))
        exact hgen xs (fun z hz => hl z (List.mem_cons_of_mem _ hz))
      rw [listProdSigma_cons, vp_mul prime_five hsig_pe hxs_pos, ih (fun z hz => hl z (List.mem_cons_of_mem _ hz))]
      simp
  have hall_p : ∀ pe ∈ factorList N, IsPrime pe.1 ∧ pe.2 ≥ 1 :=
    fun pe h => ⟨(hprops.2.2.1 pe h).1, (hprops.2.2.1 pe h).2.1⟩
  have hvp_sigma_N := hvp_prod (factorList N) hall_p
  rw [hprops.2.1] at hvp_sigma_N
  have hsum_eq : ((factorList N).map (fun pe => vp 5 (sigma (pe.1 ^ pe.2)))).sum =
      ((factorList N).map (fun pe => if pe.1 != 5 then vp 5 (sigma (pe.1 ^ pe.2)) else 0)).sum := by
    have hgen : ∀ l : List (Nat × Nat), (∀ pe ∈ l, pe.1 = 5 → vp 5 (sigma (pe.1 ^ pe.2)) = 0) →
        (l.map (fun pe => vp 5 (sigma (pe.1 ^ pe.2)))).sum =
        (l.map (fun pe => if pe.1 != 5 then vp 5 (sigma (pe.1 ^ pe.2)) else 0)).sum := by
      intro l hl
      induction l with
      | nil => simp
      | cons pe xs ih =>
        simp only [List.map_cons, List.sum_cons]
        have hrest := ih (fun z hz => hl z (List.mem_cons_of_mem _ hz))
        by_cases h5 : pe.1 = 5
        · have h0 := hl pe List.mem_cons_self h5
          rw [h5] at h0
          simp [h5, h0, hrest]
        · have hb : (pe.1 != 5) = true := by simp [h5]
          simp [hb, hrest]
    apply hgen
    intro pe _ h5
    rw [h5]
    have hmul := sigma_prime_pow_mul_sub 5 pe.2 prime_five
    have hsig_pos5 : sigma (5 ^ pe.2) > 0 := by
      rw [sigma_prime_pow 5 pe.2 prime_five]
      have hm : 1 ∈ (List.range (pe.2 + 1)).map (fun i => 5 ^ i) :=
        List.mem_map.mpr ⟨0, List.mem_range.mpr (Nat.zero_lt_succ _), Nat.pow_zero _⟩
      exact Nat.lt_of_lt_of_le (by decide : 0 < 1) (le_sum_of_mem hm)
    have hndvd5 : ¬ (5 ∣ sigma (5 ^ pe.2)) := by
      intro hd
      have h5p : 5 ∣ 5 ^ (pe.2 + 1) := dvd_self_pow_pos (by omega)
      rcases hd with ⟨t, ht⟩
      rcases h5p with ⟨u, hu⟩
      omega
    exact (vp_unique prime_five hsig_pos5 (by simp) (by simp [hndvd5])).symm
  have hbound := sum_vp5_le_of_factorList hN (factorList N) (fun _ h => h)
  dsimp only at hbound
  change ((factorList N).map (fun pe => if pe.1 != 5 then vp 5 (sigma (pe.1 ^ pe.2)) else 0)).sum ≤
      c5 * (c5 - 1) at hbound
  exact ⟨by omega, hc5_le⟩

-- ============================================================================
-- Section 4: Certificate AST, checker, and soundness theorem
-- ============================================================================

def listProdSigmaFast (l : List (Nat × Nat)) : Nat :=
  l.foldl (fun acc pe => acc * sigmaPowFast pe.1 pe.2) 1

theorem listProdSigmaFast_cons (pe : Nat × Nat) (l : List (Nat × Nat)) :
    listProdSigmaFast (pe :: l) = sigmaPowFast pe.1 pe.2 * listProdSigmaFast l := by
  unfold listProdSigmaFast
  simp only [List.foldl_cons, Nat.one_mul]
  exact foldl_mul_init (fun x => sigmaPowFast x.1 x.2) l (sigmaPowFast pe.1 pe.2)

theorem listProdSigmaFast_eq {l : List (Nat × Nat)} (hp : ∀ pe ∈ l, IsPrime pe.1) :
    listProdSigmaFast l = listProdSigma l := by
  induction l with
  | nil => decide
  | cons pe xs ih =>
    rw [listProdSigmaFast_cons, listProdSigma_cons,
      sigmaPowFast_eq (hp pe List.mem_cons_self),
      ih (fun z hz => hp z (List.mem_cons_of_mem _ hz))]

structure CertState where
  targetOmega : Nat
  fixed : List (Nat × Nat)
  free : List (Nat × Nat)
  cursor : Nat
  e5 : Nat
  v3Fixed : Nat
  v5Fixed : Nat
  mod8Fixed : Nat
  forbidV5 : List Nat
  deriving Repr

def phi5Val (x : Nat) : Nat :=
  1 + x * (1 + x * (1 + x * (1 + x)))

theorem phi5Val_eq (x : Nat) : phi5Val x = 1 + x + x ^ 2 + x ^ 3 + x ^ 4 := by
  unfold phi5Val
  simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul, Nat.mul_add, Nat.mul_one, Nat.mul_assoc]
  omega

inductive Witness5 where
  | comp : (d : Nat) → Witness5
  | esc : (q : Nat) → (cert : PrattCert) → Witness5

def nextMod10Eq1 (n : Nat) : Nat :=
  let r := n % 10
  if r ≤ 1 then n + (1 - r) else n + (11 - r)

theorem nextMod10Eq1_ge (n : Nat) : n ≤ nextMod10Eq1 n := by
  by_cases h : n % 10 ≤ 1 <;> simp [nextMod10Eq1, h] <;> omega

theorem nextMod10Eq1_mod10 (n : Nat) : nextMod10Eq1 n % 10 = 1 := by
  by_cases h : n % 10 ≤ 1 <;> simp [nextMod10Eq1, h] <;> omega

theorem nextMod10Eq1_le_of_mod10 {n x : Nat} (hle : n ≤ x) (hx : x % 10 = 1) :
    nextMod10Eq1 n ≤ x := by
  by_cases h : n % 10 ≤ 1 <;> simp [nextMod10Eq1, h] <;> omega

inductive OrderReason where
  | self : OrderReason
  | v3Exhausted : OrderReason
  | v5Exhausted : OrderReason
  | evenPeriod : (period : Nat) → (facs : List (Nat × Nat × PrattCert)) → OrderReason
  | oddOrderEscape : (ord : Nat) → (ordFacs : List (Nat × Nat × PrattCert)) →
      (escapeP : Nat) → (cert : PrattCert) → OrderReason

inductive CertTree where
  | ubPrune : (remBounds : List Nat) → (compWitnesses : List (Nat × Nat)) → CertTree
  | lbPrune : CertTree
  | v3Overflow : CertTree
  | v3Missing : CertTree
  | v5Overflow : CertTree
  | v5Missing : CertTree
  | mod4Prune : CertTree
  | mod8Prune : CertTree
  | forceOverflow : (p e q : Nat) → (cert : PrattCert) → CertTree
  | forceFactor : (p e q : Nat) → (cert : PrattCert) → (child : CertTree) → CertTree
  | orderRefute : (p : Nat) → (reasons : List (Nat × OrderReason)) → CertTree
  | splitFree : (p : Nat) → (childFixed childInc : CertTree) → CertTree
  | branchPrime : (cap : Nat) → (cands : List (Nat × PrattCert × CertTree)) →
      (compWitnesses : List (Nat × Nat)) → (tailUb : CertTree) → CertTree
  | v5SplitOverflow : (w : Nat) → (qs : List (Nat × PrattCert)) → (childForbid : CertTree) → CertTree
  | v5SplitForce : (w : Nat) → (qs : List (Nat × PrattCert)) →
      (childForce childForbid : CertTree) → CertTree
  | lbCursorBump : (newCur : Nat) → (child : CertTree) → CertTree
  | branchPrime5 : (cap : Nat) → (cands : List (Nat × PrattCert × CertTree)) →
      (wits : List Witness5) → (tailUb : CertTree) → CertTree
  | magPrune : (remBounds : List Nat) → (compWitnesses : List (Nat × Nat)) → CertTree

def pairwiseLtNat : List Nat → Bool
  | [] => true
  | [_] => true
  | x :: y :: rest => x < y && pairwiseLtNat (y :: rest)

def checkOrderReason (p e5 v3Fixed v5Fixed mod8Fixed : Nat) (knownS : List Nat)
    (q : Nat) (reason : OrderReason) : Bool :=
  let _ := mod8Fixed
  match reason with
  | .self => q == p
  | .v3Exhausted => q == 3 && v3Fixed == 2
  | .v5Exhausted => q == 5 && v5Fixed == e5 - 1
  | .evenPeriod period facs =>
    q ≥ 2 && period ≥ 2 && period % 2 == 0 &&
      powMod p period q == 1 && checkPrattFacs q p facs 1 period
  | .oddOrderEscape ord ordFacs escapeP cert =>
    ord ≥ 3 && ord % 2 == 1 && powMod p ord q == 1 &&
      (if p % q == 1 then ord == q else checkPrattFacs q p ordFacs 1 ord) &&
      escapeP ≥ 5 && escapeP != p && !(escapeP ∈ knownS) &&
      checkPratt escapeP cert &&
      (if p % escapeP == 1 then ord % escapeP == 0 else powMod p ord escapeP == 1)

def checkCompWitness (x d : Nat) : Bool :=
  d ≥ 2 && d < x && x % d == 0

def checkRangeCompAux : Nat → Nat → Nat → List Nat → List (Nat × Nat) → Bool
  | 0, cur, limit, _, _ => decide (cur ≥ limit)
  | fuel + 1, cur, limit, accept, wits =>
    if cur ≥ limit then true
    else if cur ∈ accept then
      checkRangeCompAux fuel (cur + 2) limit accept wits
    else
      match wits with
      | (wx, wd) :: ws =>
        wx == cur && checkCompWitness wx wd && checkRangeCompAux fuel (cur + 2) limit accept ws
      | [] => false

def checkRangeComp (cur limit : Nat) (accept : List Nat) (wits : List (Nat × Nat)) : Bool :=
  checkRangeCompAux ((limit - cur) / 2 + 1) cur limit accept wits

theorem checkRangeComp_sound {cur limit : Nat} {accept : List Nat} {wits : List (Nat × Nat)}
    (hodd : cur % 2 = 1) (h : checkRangeComp cur limit accept wits = true) :
    ∀ x, cur ≤ x → x < limit → IsPrime x → x % 2 = 1 → x ∈ accept := by
  have hterm : ∀ fuel cur wits, cur % 2 = 1 →
      checkRangeCompAux fuel cur limit accept wits = true →
      ∀ x, cur ≤ x → x < limit → IsPrime x → x % 2 = 1 → x ∈ accept := by
    intro fuel
    induction fuel with
    | zero =>
      intro cur wits _ hchk x hx1 hx2 _ _
      simp only [checkRangeCompAux, decide_eq_true_eq] at hchk
      omega
    | succ fuel ih =>
      intro cur wits hcur_odd hchk x hx1 hx2 hxp hx_odd
      by_cases hge : cur ≥ limit
      · omega
      · unfold checkRangeCompAux at hchk
        simp only [hge, ↓reduceIte] at hchk
        by_cases hx_cur : x = cur
        · subst hx_cur
          by_cases hin : x ∈ accept
          · exact hin
          · exfalso
            simp [hin] at hchk
            cases hw : wits with
            | nil => simp [hw] at hchk
            | cons wd ws =>
              rw [hw] at hchk
              simp only [Bool.and_eq_true, beq_iff_eq] at hchk
              rcases hchk with ⟨⟨heqx, hcomp⟩, _⟩
              subst heqx
              unfold checkCompWitness at hcomp
              simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hcomp
              rcases hxp.2 wd.2 (Nat.dvd_of_mod_eq_zero hcomp.2) with h1 | hdp <;> omega
        · have hx_ge2 : cur + 2 ≤ x := by omega
          by_cases hin : cur ∈ accept
          · simp [hin] at hchk
            exact ih (cur + 2) wits (by omega) hchk x hx_ge2 hx2 hxp hx_odd
          · simp [hin] at hchk
            cases hw : wits with
            | nil => simp [hw] at hchk
            | cons wd ws =>
              rw [hw] at hchk
              simp only [Bool.and_eq_true, beq_iff_eq] at hchk
              exact ih (cur + 2) ws (by omega) hchk.2 x hx_ge2 hx2 hxp hx_odd
  exact hterm ((limit - cur) / 2 + 1) cur wits hodd h

def updateFree (free : List (Nat × Nat)) (p newE : Nat) : List (Nat × Nat) :=
  free.map (fun pf => if pf.1 == p then (p, newE) else pf)

def removeFree (free : List (Nat × Nat)) (p : Nat) : List (Nat × Nat) :=
  free.filter (fun pf => pf.1 != p)

def listProdSigFixed (l : List (Nat × Nat)) : Nat :=
  l.foldl (fun acc pe => acc * sigmaPowFast pe.1 pe.2) 1

def listProdPowList (l : List (Nat × Nat)) : Nat :=
  l.foldl (fun acc pe => acc * pe.1 ^ pe.2) 1

def listProdPList (l : List (Nat × Nat)) : Nat :=
  l.foldl (fun acc pe => acc * pe.1) 1

def listProdSub1List (l : List (Nat × Nat)) : Nat :=
  l.foldl (fun acc pe => acc * (pe.1 - 1)) 1

def prodNat (l : List Nat) : Nat := l.foldl (· * ·) 1
def prodSub1Nat (l : List Nat) : Nat := l.foldl (fun acc q => acc * (q - 1)) 1

def checkRange5Aux : Nat → Nat → Nat → List Nat → List Nat → List Witness5 → Bool
  | 0, cur, limit, _, _, _ => decide (cur ≥ limit)
  | fuel + 1, cur, limit, known, accept, wits =>
    if cur ≥ limit then true
    else if cur ∈ accept then
      checkRange5Aux fuel (cur + 10) limit known accept wits
    else
      match wits with
      | .comp d :: ws =>
        checkCompWitness cur d && checkRange5Aux fuel (cur + 10) limit known accept ws
      | .esc q cert :: ws =>
        q ≥ 7 && q != cur && !(q ∈ known) && checkPratt q cert &&
          phi5Val cur % q == 0 && checkRange5Aux fuel (cur + 10) limit known accept ws
      | [] => false

def checkRange5 (cur limit : Nat) (known accept : List Nat) (wits : List Witness5) : Bool :=
  checkRange5Aux ((limit - cur) / 10 + 1) cur limit known accept wits

theorem checkRange5_sound {cur limit : Nat} {known accept : List Nat} {wits : List Witness5}
    (hmod10 : cur % 10 = 1) (h : checkRange5 cur limit known accept wits = true) :
    ∀ x, cur ≤ x → x < limit → x % 10 = 1 → IsPrime x →
      (∀ q, IsPrime q → q ≥ 7 → q ∣ phi5Val x → q = x ∨ q ∈ known) →
      x ∈ accept := by
  have hterm : ∀ fuel cur wits, cur % 10 = 1 →
      checkRange5Aux fuel cur limit known accept wits = true →
      ∀ x, cur ≤ x → x < limit → x % 10 = 1 → IsPrime x →
        (∀ q, IsPrime q → q ≥ 7 → q ∣ phi5Val x → q = x ∨ q ∈ known) →
        x ∈ accept := by
    intro fuel
    induction fuel with
    | zero =>
      intro cur wits _ hchk x hx1 hx2 _ _ _
      simp only [checkRange5Aux, decide_eq_true_eq] at hchk
      omega
    | succ fuel ih =>
      intro cur wits hcur10 hchk x hx1 hx2 hx10 hxp hphi
      by_cases hge : cur ≥ limit
      · omega
      · unfold checkRange5Aux at hchk
        simp only [hge, ↓reduceIte] at hchk
        by_cases hx_cur : x = cur
        · subst hx_cur
          by_cases hin : x ∈ accept
          · exact hin
          · exfalso
            simp [hin] at hchk
            cases hw : wits with
            | nil => simp [hw] at hchk
            | cons w ws =>
              rw [hw] at hchk
              cases w with
              | comp wd =>
                simp only [Bool.and_eq_true] at hchk
                unfold checkCompWitness at hchk
                simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hchk
                rcases hxp.2 wd (Nat.dvd_of_mod_eq_zero hchk.1.2) with h1 | hdp <;> omega
              | esc q cert =>
                simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne,
                  Bool.not_eq_true', beq_iff_eq] at hchk
                rcases hchk with ⟨⟨⟨⟨⟨hq7, hqx⟩, hqnk⟩, hcert⟩, hdvd⟩, _⟩
                have hqp : IsPrime q := isPrime_of_checkPratt hcert
                have hqdvd : q ∣ phi5Val x := Nat.dvd_of_mod_eq_zero hdvd
                rcases hphi q hqp hq7 hqdvd with heq | hmem
                · exact hqx heq
                · exact absurd hmem (decide_eq_false_iff_not.mp hqnk)
        · have hx_ge10 : cur + 10 ≤ x := by omega
          by_cases hin : cur ∈ accept
          · simp [hin] at hchk
            exact ih (cur + 10) wits (by omega) hchk x hx_ge10 hx2 hx10 hxp hphi
          · simp [hin] at hchk
            cases hw : wits with
            | nil => simp [hw] at hchk
            | cons w ws =>
              rw [hw] at hchk
              cases w with
              | comp wd =>
                simp only [Bool.and_eq_true] at hchk
                exact ih (cur + 10) ws (by omega) hchk.2 x hx_ge10 hx2 hx10 hxp hphi
              | esc q cert =>
                simp only [Bool.and_eq_true] at hchk
                exact ih (cur + 10) ws (by omega) hchk.2 x hx_ge10 hx2 hx10 hxp hphi
  exact hterm ((limit - cur) / 10 + 1) cur wits hmod10 h

def checkUbBounds (cursor rem : Nat) (bounds known : List Nat) (wits : List (Nat × Nat)) : Bool :=
  bounds.length == rem && pairwiseLtNat bounds &&
    bounds.all (fun b => b ≥ cursor && !(b ∈ known)) &&
    match bounds.getLast? with
    | none => true
    | some last => checkRangeComp cursor (last + 2) (known ++ bounds) wits

mutual
  def checkCertBound (bound : Nat) (st : CertState) : CertTree → Bool
    | .ubPrune remBounds wits =>
      let used := st.fixed.length + st.free.length
      if used > st.targetOmega then false
      else
        let rem := st.targetOmega - used
        let known := st.fixed.map Prod.fst ++ st.free.map Prod.fst
        checkUbBounds st.cursor rem remBounds known wits &&
          let num := listProdSigFixed st.fixed * listProdPList st.free * prodNat remBounds
          let den := listProdPowList st.fixed * listProdSub1List st.free * prodSub1Nat remBounds
          if st.free.isEmpty && remBounds.isEmpty then 5 * num < 9 * den else 5 * num ≤ 9 * den
    | .lbPrune =>
      let used := st.fixed.length + st.free.length
      if used > st.targetOmega then false
      else
        let rem := st.targetOmega - used
        let num := listProdSigFixed st.fixed * listProdSigFixed st.free
        let den := listProdPowList st.fixed * listProdPowList st.free
        9 * den < 5 * num || (9 * den == 5 * num && rem > 0)
    | .v3Overflow => st.v3Fixed > 2
    | .v3Missing =>
      let used := st.fixed.length + st.free.length
      used == st.targetOmega && st.v3Fixed < 2 && st.free.all (fun pf => pf.1 % 3 != 1)
    | .v5Overflow => st.v5Fixed > st.e5 - 1
    | .v5Missing =>
      let used := st.fixed.length + st.free.length
      used == st.targetOmega && st.v5Fixed < st.e5 - 1 &&
        st.free.all (fun pf => pf.1 % 5 != 1 || pf.1 ∈ st.forbidV5)
    | .mod4Prune =>
      let used := st.fixed.length + st.free.length
      used == st.targetOmega && st.mod8Fixed % 4 != 1 && st.free.all (fun pf => pf.1 % 4 != 1)
    | .mod8Prune =>
      let used := st.fixed.length + st.free.length
      used == st.targetOmega && st.mod8Fixed != 5 && st.free.all (fun pf => pf.1 % 8 == 7)
    | .forceOverflow p e q cert =>
      let used := st.fixed.length + st.free.length
      let known := st.fixed.map Prod.fst ++ st.free.map Prod.fst
      used == st.targetOmega && (p, e) ∈ st.fixed && q ≥ 5 && q != 3 && !(q ∈ known) &&
        checkPratt q cert && sigmaPowFast p e % q == 0
    | .forceFactor p e q cert child =>
      let used := st.fixed.length + st.free.length
      if used ≥ st.targetOmega then false
      else
        let known := st.fixed.map Prod.fst ++ st.free.map Prod.fst
        (p, e) ∈ st.fixed && q ≥ 5 && q != 3 && !(q ∈ known) &&
          checkPratt q cert && sigmaPowFast p e % q == 0 &&
          checkCertBound bound { st with free := (q, 2) :: st.free } child
    | .orderRefute p reasons =>
      let used := st.fixed.length + st.free.length
      let known := st.fixed.map Prod.fst ++ st.free.map Prod.fst
      used == st.targetOmega && st.free.any (fun pf => pf.1 == p) &&
        let s3 := 3 :: known
        s3.all (fun q =>
          reasons.any (fun qr => qr.1 == q && checkOrderReason p st.e5 st.v3Fixed st.v5Fixed st.mod8Fixed known q qr.2))
    | .splitFree p childFixed childInc =>
      match st.free.find? (fun pf => pf.1 == p) with
      | none => false
      | some (_, minE) =>
        let addV3 := if p == 5 then 0 else vpFast 3 (sigmaPowFast p minE)
        let addV5 := if p == 5 then 0 else vpFast 5 (sigmaPowFast p minE)
        let addMod8 := sigmaPowFast p minE % 8
        let stFixed := { st with
          fixed := (p, minE) :: st.fixed,
          free := removeFree st.free p,
          v3Fixed := st.v3Fixed + addV3,
          v5Fixed := st.v5Fixed + addV5,
          mod8Fixed := (st.mod8Fixed * addMod8) % 8 }
        let stInc := { st with free := updateFree st.free p (minE + 2) }
        checkCertBound bound stFixed childFixed && checkCertBound bound stInc childInc
    | .branchPrime cap cands wits tailUb =>
      let known := st.fixed.map Prod.fst ++ st.free.map Prod.fst
      let candPs := cands.map Prod.fst
      st.cursor % 2 == 1 && cap ≥ st.cursor &&
        pairwiseLtNat candPs &&
        candPs.all (fun q => st.cursor ≤ q && q < cap && !(q ∈ known)) &&
        checkRangeComp st.cursor cap (known ++ candPs) wits &&
        checkBranchCandsBound bound st cands &&
        checkCertBound bound { st with cursor := if cap % 2 == 0 then cap + 1 else cap } tailUb
    | .v5SplitOverflow w qs childForbid =>
      let known := st.fixed.map Prod.fst ++ st.free.map Prod.fst
      let qPs := qs.map Prod.fst
      st.free.any (fun pf => pf.1 == w) && w % 5 == 1 && pairwiseLtNat qPs &&
        qs.all (fun qc => qc.1 ≥ 7 && !(qc.1 ∈ known) && checkPratt qc.1 qc.2 && phi5Val w % qc.1 == 0) &&
        st.fixed.length + st.free.length + qs.length > st.targetOmega &&
        checkCertBound bound { st with forbidV5 := w :: st.forbidV5 } childForbid
    | .v5SplitForce w qs childForce childForbid =>
      match st.free.find? (fun pf => pf.1 == w) with
      | none => false
      | some (_, minE) =>
        let known := st.fixed.map Prod.fst ++ st.free.map Prod.fst
        let qPs := qs.map Prod.fst
        let newFree := qPs.map (fun q => (q, 2)) ++ updateFree st.free w (max minE 4)
        w % 5 == 1 && pairwiseLtNat qPs &&
          qs.all (fun qc => qc.1 ≥ 7 && !(qc.1 ∈ known) && checkPratt qc.1 qc.2 && phi5Val w % qc.1 == 0) &&
          st.fixed.length + st.free.length + qs.length ≤ st.targetOmega &&
          checkCertBound bound { st with free := newFree } childForce &&
          checkCertBound bound { st with forbidV5 := w :: st.forbidV5 } childForbid
    | .lbCursorBump newCur child =>
      let lbNum := listProdSigFixed st.fixed * listProdSigFixed st.free
      let lbDen := listProdPowList st.fixed * listProdPowList st.free
      st.fixed.length + st.free.length + 1 == st.targetOmega &&
        newCur ≥ st.cursor && newCur % 2 == 1 && 5 * lbNum < 9 * lbDen &&
        (newCur - 2) * (9 * lbDen - 5 * lbNum) ≤ 5 * lbNum &&
        checkCertBound bound { st with cursor := newCur } child
    | .branchPrime5 cap cands wits tailUb =>
      let used := st.fixed.length + st.free.length
      let known := st.fixed.map Prod.fst ++ st.free.map Prod.fst
      let candPs := cands.map Prod.fst
      used + 1 == st.targetOmega &&
        st.v5Fixed < st.e5 - 1 &&
        st.free.all (fun pf => pf.1 % 5 != 1 || pf.1 ∈ st.forbidV5) &&
        st.cursor % 2 == 1 && cap ≥ st.cursor &&
        pairwiseLtNat candPs &&
        candPs.all (fun q => st.cursor ≤ q && q < cap && !(q ∈ known)) &&
        checkRange5 (nextMod10Eq1 st.cursor) cap known (known ++ candPs) wits &&
        checkBranchCandsBound bound st cands &&
        checkCertBound bound { st with cursor := if cap % 2 == 0 then cap + 1 else cap } tailUb
    | .magPrune remBounds wits =>
      if bound == 0 then false
      else
        let used := st.fixed.length + st.free.length
        if used > st.targetOmega then false
        else
          let rem := st.targetOmega - used
          let known := st.fixed.map Prod.fst ++ st.free.map Prod.fst
          checkUbBounds st.cursor rem remBounds known wits &&
            let baseLb := listProdPowList st.fixed * listProdPowList st.free * prodNat remBounds * prodNat remBounds
            let hasFourth := st.fixed.any (fun pe => pe.1 ≥ 11 && pe.2 ≥ 4) ||
                             st.free.any (fun pf => pf.1 ≥ 11 && pf.2 ≥ 4)
            let lb := if hasFourth then baseLb else baseLb * 121
            decide (bound < lb)

  def checkBranchCandsBound (bound : Nat) (st : CertState) : List (Nat × PrattCert × CertTree) → Bool
    | [] => true
    | (q, cert, ch) :: rest =>
      checkPratt q cert &&
        checkCertBound bound { st with free := (q, 2) :: st.free, cursor := q + 2 } ch &&
        checkBranchCandsBound bound st rest
end

def checkCert (st : CertState) (t : CertTree) : Bool :=
  checkCertBound 0 st t

def checkBranchCands (st : CertState) (cands : List (Nat × PrattCert × CertTree)) : Bool :=
  checkBranchCandsBound 0 st cands

-- ============================================================================
-- Section 5: Certificate Soundness Proof & Root Instantiation
-- ============================================================================

theorem listProdSigFixed_cons (pe : Nat × Nat) (l : List (Nat × Nat)) :
    listProdSigFixed (pe :: l) = sigmaPowFast pe.1 pe.2 * listProdSigFixed l := by
  unfold listProdSigFixed
  simp only [List.foldl_cons, Nat.one_mul]
  exact foldl_mul_init (fun x => sigmaPowFast x.1 x.2) l (sigmaPowFast pe.1 pe.2)

theorem listProdSigFixed_eq {l : List (Nat × Nat)} (hp : ∀ pe ∈ l, IsPrime pe.1) :
    listProdSigFixed l = listProdSigma l :=
  listProdSigmaFast_eq hp

theorem listProdPowList_eq (l : List (Nat × Nat)) :
    listProdPowList l = listProdPow l := rfl

theorem listProdPList_eq (l : List (Nat × Nat)) :
    listProdPList l = listProdP l := rfl

theorem listProdSub1List_eq (l : List (Nat × Nat)) :
    listProdSub1List l = listProdSub1 l := rfl

theorem prodNat_cons (x : Nat) (l : List Nat) :
    prodNat (x :: l) = x * prodNat l := by
  unfold prodNat
  simp only [List.foldl_cons, Nat.one_mul]
  exact foldl_mul_init id l x

theorem prodSub1Nat_cons (x : Nat) (l : List Nat) :
    prodSub1Nat (x :: l) = (x - 1) * prodSub1Nat l := by
  unfold prodSub1Nat
  simp only [List.foldl_cons, Nat.one_mul]
  exact foldl_mul_init (fun q => q - 1) l (x - 1)

theorem prodNat_pos {l : List Nat} (hl : ∀ x ∈ l, x ≥ 1) : prodNat l ≥ 1 := by
  induction l with
  | nil => decide
  | cons x xs ih =>
    rw [prodNat_cons]
    exact Nat.mul_pos (hl x List.mem_cons_self) (ih (fun z hz => hl z (List.mem_cons_of_mem _ hz)))

theorem prodSub1Nat_pos {l : List Nat} (hl : ∀ x ∈ l, x ≥ 2) : prodSub1Nat l ≥ 1 := by
  induction l with
  | nil => decide
  | cons x xs ih =>
    rw [prodSub1Nat_cons]
    have hx := hl x List.mem_cons_self
    exact Nat.mul_pos (by omega) (ih (fun z hz => hl z (List.mem_cons_of_mem _ hz)))

theorem listProdPow_append (l₁ l₂ : List (Nat × Nat)) :
    listProdPow (l₁ ++ l₂) = listProdPow l₁ * listProdPow l₂ := by
  induction l₁ with
  | nil =>
    have h0 : listProdPow [] = 1 := by decide
    simp [h0]
  | cons x xs ih =>
    rw [List.cons_append, listProdPow_cons, listProdPow_cons, ih, Nat.mul_assoc]

theorem listProdSigma_append (l₁ l₂ : List (Nat × Nat)) :
    listProdSigma (l₁ ++ l₂) = listProdSigma l₁ * listProdSigma l₂ := by
  induction l₁ with
  | nil =>
    have h0 : listProdSigma [] = 1 := by decide
    simp [h0]
  | cons x xs ih =>
    rw [List.cons_append, listProdSigma_cons, listProdSigma_cons, ih, Nat.mul_assoc]

theorem foldl_mul_erase {α : Type} [DecidableEq α] (f : α → Nat) :
    ∀ (l : List α) (a : α), a ∈ l →
      (l.erase a).foldl (fun acc x => acc * f x) 1 * f a = l.foldl (fun acc x => acc * f x) 1 := by
  intro l
  induction l with
  | nil => intro a ha; cases ha
  | cons x xs ih =>
    intro a ha
    simp only [List.foldl_cons, Nat.one_mul]
    rw [foldl_mul_init f xs (f x)]
    by_cases hxa : x = a
    · subst hxa
      rw [List.erase_cons_head]
      rw [Nat.mul_comm (xs.foldl (fun acc y => acc * f y) 1) (f x)]
    · rw [List.erase_cons_tail (by simp [hxa])]
      simp only [List.foldl_cons, Nat.one_mul]
      rw [foldl_mul_init f (xs.erase a) (f x)]
      rcases List.mem_cons.mp ha with hax | haxs
      · exact absurd hax.symm hxa
      · rw [Nat.mul_assoc, ih a haxs]

theorem foldl_mul_eq_of_nodup_subset_len {α : Type} [DecidableEq α] (f : α → Nat) :
    ∀ {l₁ l₂ : List α}, l₁.Nodup → l₂.Nodup → l₁.length = l₂.length →
      (∀ x, x ∈ l₁ → x ∈ l₂) →
      l₁.foldl (fun acc x => acc * f x) 1 = l₂.foldl (fun acc x => acc * f x) 1 := by
  intro l₁
  induction l₁ with
  | nil =>
    intro l₂ _ _ hlen _
    cases l₂ with
    | nil => rfl
    | cons _ _ => simp at hlen
  | cons a t ih =>
    intro l₂ hn1 hn2 hlen hsub
    have hc := List.nodup_cons.mp hn1
    have ha_mem : a ∈ l₂ := hsub a List.mem_cons_self
    have hlen_erase : (l₂.erase a).length = t.length := by
      have h := List.length_erase_of_mem ha_mem
      have hpos : l₂.length ≥ 1 := by
        cases l₂ with
        | nil => cases ha_mem
        | cons _ _ => simp
      simp only [List.length_cons] at hlen
      omega
    have ht_sub : ∀ x, x ∈ t → x ∈ l₂.erase a := by
      intro x hx
      have hne : x ≠ a := fun h => hc.1 (h ▸ hx)
      exact (List.mem_erase_of_ne hne).mpr (hsub x (List.mem_cons_of_mem _ hx))
    have ih_res := ih hc.2 (List.Nodup.erase a hn2) hlen_erase.symm ht_sub
    simp only [List.foldl_cons, Nat.one_mul]
    rw [foldl_mul_init f t (f a), ih_res, Nat.mul_comm (f a), foldl_mul_erase f l₂ a ha_mem]

theorem map_sum_erase {α : Type} [DecidableEq α] (f : α → Nat) :
    ∀ (l : List α) (a : α), a ∈ l →
      ((l.erase a).map f).sum + f a = (l.map f).sum := by
  intro l
  induction l with
  | nil => intro a ha; cases ha
  | cons x xs ih =>
    intro a ha
    simp only [List.map_cons, List.sum_cons]
    by_cases hxa : x = a
    · subst hxa
      rw [List.erase_cons_head]
      omega
    · rw [List.erase_cons_tail (by simp [hxa])]
      simp only [List.map_cons, List.sum_cons]
      rcases List.mem_cons.mp ha with hax | haxs
      · exact absurd hax.symm hxa
      · have := ih a haxs; omega

theorem map_sum_eq_of_nodup_subset_len {α : Type} [DecidableEq α] (f : α → Nat) :
    ∀ {l₁ l₂ : List α}, l₁.Nodup → l₂.Nodup → l₁.length = l₂.length →
      (∀ x, x ∈ l₁ → x ∈ l₂) → (l₁.map f).sum = (l₂.map f).sum := by
  intro l₁
  induction l₁ with
  | nil =>
    intro l₂ _ _ hlen _
    cases l₂ with
    | nil => rfl
    | cons _ _ => simp at hlen
  | cons a t ih =>
    intro l₂ hn1 hn2 hlen hsub
    have hc := List.nodup_cons.mp hn1
    have ha_mem : a ∈ l₂ := hsub a List.mem_cons_self
    have hlen_erase : (l₂.erase a).length = t.length := by
      have h := List.length_erase_of_mem ha_mem
      have hpos : l₂.length ≥ 1 := by
        cases l₂ with
        | nil => cases ha_mem
        | cons _ _ => simp
      simp only [List.length_cons] at hlen
      omega
    have ht_sub : ∀ x, x ∈ t → x ∈ l₂.erase a := by
      intro x hx
      have hne : x ≠ a := fun h => hc.1 (h ▸ hx)
      exact (List.mem_erase_of_ne hne).mpr (hsub x (List.mem_cons_of_mem _ hx))
    have ih_res := ih hc.2 (List.Nodup.erase a hn2) hlen_erase.symm ht_sub
    simp only [List.map_cons, List.sum_cons]
    rw [ih_res]
    have hs := map_sum_erase f l₂ a ha_mem
    omega

theorem mem_of_nodup_subset_len {α : Type} [DecidableEq α] :
    ∀ {l₁ l₂ : List α}, l₁.Nodup → l₂.Nodup → l₂.length ≤ l₁.length →
      (∀ x, x ∈ l₁ → x ∈ l₂) → ∀ x, x ∈ l₂ → x ∈ l₁ := by
  intro l₁
  induction l₁ with
  | nil =>
    intro l₂ _ _ hlen _ x hx
    cases l₂ with
    | nil => cases hx
    | cons _ _ => simp at hlen
  | cons a t ih =>
    intro l₂ hn1 hn2 hlen hsub x hx
    have hc := List.nodup_cons.mp hn1
    have ha_mem : a ∈ l₂ := hsub a List.mem_cons_self
    by_cases hxa : x = a
    · exact hxa ▸ List.mem_cons_self
    · have hlen_erase : (l₂.erase a).length ≤ t.length := by
        have h := List.length_erase_of_mem ha_mem
        have hpos : l₂.length ≥ 1 := by
          cases l₂ with
          | nil => cases ha_mem
          | cons _ _ => simp
        simp only [List.length_cons] at hlen
        omega
      have ht_sub : ∀ y, y ∈ t → y ∈ l₂.erase a := by
        intro y hy
        have hne : y ≠ a := fun h => hc.1 (h ▸ hy)
        exact (List.mem_erase_of_ne hne).mpr (hsub y (List.mem_cons_of_mem _ hy))
      have hx_er : x ∈ l₂.erase a := (List.mem_erase_of_ne hxa).mpr hx
      exact List.mem_cons_of_mem a (ih hc.2 (List.Nodup.erase a hn2) hlen_erase ht_sub x hx_er)

theorem nodup_of_map_fst {l : List (Nat × Nat)} (h : (l.map Prod.fst).Nodup) : l.Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons x xs ih =>
    simp only [List.map_cons, List.nodup_cons] at h
    refine List.nodup_cons.mpr ⟨?_, ih h.2⟩
    intro hx
    exact h.1 (List.mem_map.mpr ⟨x, hx, rfl⟩)

theorem pairwiseLtNat_iff {l : List Nat} : pairwiseLtNat l = true ↔ l.Pairwise (· < ·) := by
  induction l with
  | nil => simp [pairwiseLtNat]
  | cons x xs ih =>
    cases xs with
    | nil => simp [pairwiseLtNat]
    | cons y rest =>
      simp only [pairwiseLtNat, Bool.and_eq_true, decide_eq_true_eq]
      rw [List.pairwise_cons]
      constructor
      · rintro ⟨hxy, hrest⟩
        have hp := ih.mp hrest
        refine ⟨?_, hp⟩
        intro z hz
        rcases List.mem_cons.mp hz with rfl | hzr
        · exact hxy
        · exact Nat.lt_trans hxy ((List.pairwise_cons.mp hp).1 z hzr)
      · rintro ⟨hhead, hp⟩
        exact ⟨hhead y List.mem_cons_self, ih.mpr hp⟩

theorem pairwise_filter {α : Type} {R : α → α → Prop} {p : α → Bool} :
    ∀ {l : List α}, l.Pairwise R → (l.filter p).Pairwise R := by
  intro l h
  induction h with
  | nil => simp
  | @cons a l ha _ ih =>
    simp only [List.filter_cons]
    split
    · exact List.pairwise_cons.mpr ⟨fun b hb => ha b (List.mem_filter.mp hb).1, ih⟩
    · exact ih

theorem pairwiseLt_map_fst_of_pairwise {l : List (Nat × Nat)} (h : l.Pairwise (·.1 < ·.1)) :
    (l.map Prod.fst).Pairwise (· < ·) := by
  induction h with
  | nil => simp
  | @cons a l ha _ ih =>
    simp only [List.map_cons, List.pairwise_cons]
    refine ⟨?_, ih⟩
    intro x hx
    rcases List.mem_map.mp hx with ⟨b, hb, rfl⟩
    exact ha b hb

theorem pairwiseLt_embed :
    ∀ {B R : List Nat} {last : Nat},
      B.Pairwise (· < ·) → R.Pairwise (· < ·) → B.length = R.length →
      (∀ b ∈ B, b ≥ 2) → (∀ b ∈ B, b ≤ last) → (∀ r ∈ R, r ≤ last → r ∈ B) →
      prodSub1Nat B * listProd R ≤ prodNat B * listProd (R.map (· - 1)) := by
  intro B
  induction B with
  | nil =>
    intro R last _ _ hlen _ _ _
    cases R with
    | nil => simp [prodNat, prodSub1Nat, listProd]
    | cons _ _ => simp at hlen
  | cons b B' ih =>
    intro R last hB hR hlen hB2 hBlast hsub
    cases R with
    | nil => simp at hlen
    | cons r R' =>
      have hB_cons := List.pairwise_cons.mp hB
      have hR_cons := List.pairwise_cons.mp hR
      have hlen' : B'.length = R'.length := by simp at hlen; exact hlen
      have hb2 : b ≥ 2 := hB2 b List.mem_cons_self
      have hbr : b ≤ r := by
        by_cases hrl : r ≤ last
        · rcases List.mem_cons.mp (hsub r List.mem_cons_self hrl) with rfl | hrB'
          · exact Nat.le_refl _
          · exact Nat.le_of_lt (hB_cons.1 r hrB')
        · have hb_le := hBlast b List.mem_cons_self
          omega
      have hratio : r * (b - 1) ≤ b * (r - 1) := ratio_mono hb2 hbr
      have hsub' : ∀ r' ∈ R', r' ≤ last → r' ∈ B' := by
        intro r' hr' hr'l
        have hr_lt_r' : r < r' := hR_cons.1 r' hr'
        rcases List.mem_cons.mp (hsub r' (List.mem_cons_of_mem _ hr') hr'l) with rfl | hr'B'
        · omega
        · exact hr'B'
      have ih_res := ih hB_cons.2 hR_cons.2 hlen'
        (fun x hx => hB2 x (List.mem_cons_of_mem _ hx))
        (fun x hx => hBlast x (List.mem_cons_of_mem _ hx))
        hsub'
      rw [prodNat_cons, prodSub1Nat_cons, List.map_cons, listProd_cons, listProd_cons]
      calc ((b - 1) * prodSub1Nat B') * (r * listProd R')
          = (r * (b - 1)) * (prodSub1Nat B' * listProd R') := by
            simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
        _ ≤ (r * (b - 1)) * (prodNat B' * listProd (R'.map (· - 1))) :=
            Nat.mul_le_mul_left _ ih_res
        _ = (prodNat B' * listProd (R'.map (· - 1))) * (r * (b - 1)) := Nat.mul_comm _ _
        _ ≤ (prodNat B' * listProd (R'.map (· - 1))) * (b * (r - 1)) :=
            Nat.mul_le_mul_left _ hratio
        _ = (b * prodNat B') * ((r - 1) * listProd (R'.map (· - 1))) := by
            simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]

theorem pairwiseLt_prod_le :
    ∀ {B R : List Nat} {last : Nat},
      B.Pairwise (· < ·) → R.Pairwise (· < ·) → B.length = R.length →
      (∀ b ∈ B, b ≥ 2) → (∀ b ∈ B, b ≤ last) → (∀ r ∈ R, r ≤ last → r ∈ B) →
      prodNat B ≤ listProd R := by
  intro B
  induction B with
  | nil =>
    intro R last _ _ hlen _ _ _
    cases R with
    | nil => simp [prodNat, listProd]
    | cons _ _ => simp at hlen
  | cons b B' ih =>
    intro R last hB hR hlen hB2 hBlast hsub
    cases R with
    | nil => simp at hlen
    | cons r R' =>
      have hB_cons := List.pairwise_cons.mp hB
      have hR_cons := List.pairwise_cons.mp hR
      have hlen' : B'.length = R'.length := by simp at hlen; exact hlen
      have hbr : b ≤ r := by
        by_cases hrl : r ≤ last
        · rcases List.mem_cons.mp (hsub r List.mem_cons_self hrl) with rfl | hrB'
          · exact Nat.le_refl _
          · exact Nat.le_of_lt (hB_cons.1 r hrB')
        · have hb_le := hBlast b List.mem_cons_self
          omega
      have hsub' : ∀ r' ∈ R', r' ≤ last → r' ∈ B' := by
        intro r' hr' hr'l
        have hr_lt_r' : r < r' := hR_cons.1 r' hr'
        rcases List.mem_cons.mp (hsub r' (List.mem_cons_of_mem _ hr') hr'l) with rfl | hr'B'
        · omega
        · exact hr'B'
      have ih_res := ih hB_cons.2 hR_cons.2 hlen'
        (fun x hx => hB2 x (List.mem_cons_of_mem _ hx))
        (fun x hx => hBlast x (List.mem_cons_of_mem _ hx))
        hsub'
      rw [prodNat_cons, listProd_cons]
      exact Nat.mul_le_mul hbr ih_res

theorem listProd_sub1_eq_listProdSub1 (l : List (Nat × Nat)) :
    listProd ((l.map Prod.fst).map (· - 1)) = listProdSub1 l := by
  induction l with
  | nil => rfl
  | cons pe xs ih =>
    rw [List.map_cons, List.map_cons, listProd_cons, listProdSub1_cons, ih]

theorem listProd_fst_eq_listProdP (l : List (Nat × Nat)) :
    listProd (l.map Prod.fst) = listProdP l := by
  induction l with
  | nil => rfl
  | cons pe xs ih =>
    rw [List.map_cons, listProd_cons, listProdP_cons, ih]

theorem prod_sigma_sub1_le :
    ∀ (l : List (Nat × Nat)), (∀ pe ∈ l, IsPrime pe.1 ∧ pe.2 ≥ 1) →
      listProdSigma l * listProdSub1 l ≤ listProdPow l * listProdP l ∧
      (l ≠ [] → listProdSigma l * listProdSub1 l < listProdPow l * listProdP l) := by
  intro l
  induction l with
  | nil =>
    intro _
    have h1 : listProdSigma [] = 1 := by decide
    have h2 : listProdSub1 [] = 1 := by decide
    have h3 : listProdPow [] = 1 := by decide
    have h4 : listProdP [] = 1 := by decide
    simp [h1, h2, h3, h4]
  | cons pe xs ih =>
    intro hl
    have hpe := hl pe List.mem_cons_self
    have ih_res := ih (fun z hz => hl z (List.mem_cons_of_mem _ hz))
    have hmul := sigma_prime_pow_mul_sub pe.1 pe.2 hpe.1
    have hp2 := hpe.1.1
    have hsingle : sigma (pe.1 ^ pe.2) * (pe.1 - 1) < pe.1 ^ pe.2 * pe.1 := by
      have hpow : pe.1 ^ (pe.2 + 1) = pe.1 ^ pe.2 * pe.1 := Nat.pow_succ _ _
      have hmul' : sigma (pe.1 ^ pe.2) * (pe.1 - 1) + 1 = pe.1 ^ pe.2 * pe.1 := by
        rw [Nat.mul_comm, ← hpow]; exact hmul
      omega
    have hxs_pos : listProdPow xs * listProdP xs ≥ 1 := by
      have hgen : ∀ ys : List (Nat × Nat), (∀ z ∈ ys, IsPrime z.1 ∧ z.2 ≥ 1) →
          listProdPow ys * listProdP ys ≥ 1 := by
        intro ys hys
        induction ys with
        | nil =>
          have ha : listProdPow [] = 1 := by decide
          have hb : listProdP [] = 1 := by decide
          simp [ha, hb]
        | cons y ys' ihy =>
          rw [listProdPow_cons, listProdP_cons]
          have hy := hys y List.mem_cons_self
          have hy2 := hy.1.1
          have hpow : y.1 ^ y.2 ≥ 1 := Nat.pow_pos (by omega)
          have ihy' := ihy (fun z hz => hys z (List.mem_cons_of_mem _ hz))
          have h1 : y.1 ^ y.2 * listProdPow ys' * (y.1 * listProdP ys') =
              (y.1 ^ y.2 * y.1) * (listProdPow ys' * listProdP ys') := by
            simp only [Nat.mul_assoc, Nat.mul_left_comm]
          rw [h1]
          exact Nat.mul_pos (Nat.mul_pos hpow (by omega)) ihy'
      exact hgen xs (fun z hz => hl z (List.mem_cons_of_mem _ hz))
    rw [listProdSigma_cons, listProdSub1_cons, listProdPow_cons, listProdP_cons]
    have hstep_eq1 : (sigma (pe.1 ^ pe.2) * listProdSigma xs) * ((pe.1 - 1) * listProdSub1 xs) =
        (sigma (pe.1 ^ pe.2) * (pe.1 - 1)) * (listProdSigma xs * listProdSub1 xs) := by
      simp only [Nat.mul_assoc, Nat.mul_left_comm]
    have hstep_eq2 : (pe.1 ^ pe.2 * listProdPow xs) * (pe.1 * listProdP xs) =
        (pe.1 ^ pe.2 * pe.1) * (listProdPow xs * listProdP xs) := by
      simp only [Nat.mul_assoc, Nat.mul_left_comm]
    rw [hstep_eq1, hstep_eq2]
    have hstrict : (sigma (pe.1 ^ pe.2) * (pe.1 - 1)) * (listProdSigma xs * listProdSub1 xs) <
        (pe.1 ^ pe.2 * pe.1) * (listProdPow xs * listProdP xs) := by
      calc (sigma (pe.1 ^ pe.2) * (pe.1 - 1)) * (listProdSigma xs * listProdSub1 xs)
          ≤ (sigma (pe.1 ^ pe.2) * (pe.1 - 1)) * (listProdPow xs * listProdP xs) :=
            Nat.mul_le_mul_left _ ih_res.1
        _ < (pe.1 ^ pe.2 * pe.1) * (listProdPow xs * listProdP xs) :=
            Nat.mul_lt_mul_of_pos_right hsingle hxs_pos
    exact ⟨Nat.le_of_lt hstrict, fun _ => hstrict⟩

theorem sigma_ratio_mono_pow {p a b : Nat} (hp : IsPrime p) (hab : a ≤ b) :
    sigma (p ^ a) * p ^ b ≤ sigma (p ^ b) * p ^ a := by
  have hp2 := hp.1
  have ha := sigma_prime_pow_mul_sub p a hp
  have hb := sigma_prime_pow_mul_sub p b hp
  have h1 : (p - 1) * (sigma (p ^ a) * p ^ b) = (p ^ (a + 1) - 1) * p ^ b := by
    rw [← Nat.mul_assoc, Nat.eq_sub_of_add_eq ha]
  have h2 : (p - 1) * (sigma (p ^ b) * p ^ a) = (p ^ (b + 1) - 1) * p ^ a := by
    rw [← Nat.mul_assoc, Nat.eq_sub_of_add_eq hb]
  have hpow_le : p ^ a ≤ p ^ b := Nat.pow_le_pow_right (by omega) hab
  have hpa_pos : p ^ a ≥ 1 := Nat.pow_pos (by omega)
  have hpb_pos : p ^ b ≥ 1 := Nat.pow_pos (by omega)
  have hpow1_a : p ^ (a + 1) ≥ 1 := Nat.pow_pos (by omega)
  have hpow1_b : p ^ (b + 1) ≥ 1 := Nat.pow_pos (by omega)
  have heq_pow : p ^ (a + 1) * p ^ b = p ^ (b + 1) * p ^ a := by
    rw [← Nat.pow_add, ← Nat.pow_add]
    have hexp : (a + 1) + b = (b + 1) + a := by omega
    rw [hexp]
  have hmul_le : (p - 1) * (sigma (p ^ a) * p ^ b) ≤ (p - 1) * (sigma (p ^ b) * p ^ a) := by
    rw [h1, h2, Nat.sub_mul, Nat.sub_mul, Nat.one_mul, Nat.one_mul, heq_pow]
    have hlt1 : p ^ a ≤ p ^ (b + 1) * p ^ a :=
      Nat.le_trans (Nat.le_refl _) (by calc p ^ a = 1 * p ^ a := (Nat.one_mul _).symm
        _ ≤ p ^ (b + 1) * p ^ a := Nat.mul_le_mul_right _ hpow1_b)
    have hlt2 : p ^ b ≤ p ^ (b + 1) * p ^ a := by
      rw [← heq_pow]
      calc p ^ b = 1 * p ^ b := (Nat.one_mul _).symm
        _ ≤ p ^ (a + 1) * p ^ b := Nat.mul_le_mul_right _ hpow1_a
    omega
  exact Nat.le_of_mul_le_mul_left hmul_le (by omega)

theorem sigma_prime_pow_gt_pow {p e : Nat} (hp : IsPrime p) (he : e ≥ 1) :
    p ^ e < sigma (p ^ e) := by
  have hp2 := hp.1
  have hm := sigma_prime_pow_mul_sub p e hp
  have hpe_ge2 : p ^ e ≥ 2 := by
    have : p ^ 1 ≤ p ^ e := Nat.pow_le_pow_right (by omega) he
    rw [Nat.pow_one] at this
    omega
  have hpow : p ^ (e + 1) = (p - 1) * p ^ e + p ^ e := by
    rw [Nat.pow_succ, Nat.mul_comm]
    have h1 : (p - 1) * p ^ e + p ^ e = (p - 1 + 1) * p ^ e := by rw [Nat.add_mul, Nat.one_mul]
    have h2 : p - 1 + 1 = p := by omega
    rw [h1, h2, Nat.mul_comm]
  have hlt : (p - 1) * p ^ e < (p - 1) * sigma (p ^ e) := by omega
  exact Nat.lt_of_mul_lt_mul_left hlt

theorem listProd_pow_lt_sigma :
    ∀ (l : List (Nat × Nat)), (∀ pe ∈ l, IsPrime pe.1 ∧ pe.2 ≥ 1) →
      listProdPow l ≤ listProdSigma l ∧ (l ≠ [] → listProdPow l < listProdSigma l) := by
  intro l
  induction l with
  | nil =>
    intro _
    have h1 : listProdPow [] = 1 := by decide
    have h2 : listProdSigma [] = 1 := by decide
    simp [h1, h2]
  | cons pe xs ih =>
    intro hl
    have hpe := hl pe List.mem_cons_self
    have ih_res := ih (fun z hz => hl z (List.mem_cons_of_mem _ hz))
    have hsingle : pe.1 ^ pe.2 < sigma (pe.1 ^ pe.2) :=
      sigma_prime_pow_gt_pow hpe.1 hpe.2
    have hxs_pos : listProdSigma xs ≥ 1 := by
      have hgen : ∀ ys : List (Nat × Nat), (∀ z ∈ ys, IsPrime z.1 ∧ z.2 ≥ 1) →
          listProdSigma ys ≥ 1 := by
        intro ys hys
        induction ys with
        | nil => decide
        | cons y ys' ihy =>
          rw [listProdSigma_cons]
          have hy := hys y List.mem_cons_self
          have hsy : sigma (y.1 ^ y.2) > 0 := by
            rw [sigma_prime_pow y.1 y.2 hy.1]
            have hm : 1 ∈ (List.range (y.2 + 1)).map (fun i => y.1 ^ i) :=
              List.mem_map.mpr ⟨0, List.mem_range.mpr (Nat.zero_lt_succ _), Nat.pow_zero _⟩
            exact Nat.lt_of_lt_of_le (by decide : 0 < 1) (le_sum_of_mem hm)
          exact Nat.mul_pos hsy (ihy (fun z hz => hys z (List.mem_cons_of_mem _ hz)))
      exact hgen xs (fun z hz => hl z (List.mem_cons_of_mem _ hz))
    rw [listProdPow_cons, listProdSigma_cons]
    have hstrict : pe.1 ^ pe.2 * listProdPow xs < sigma (pe.1 ^ pe.2) * listProdSigma xs := by
      calc pe.1 ^ pe.2 * listProdPow xs
          ≤ pe.1 ^ pe.2 * listProdSigma xs := Nat.mul_le_mul_left _ ih_res.1
        _ < sigma (pe.1 ^ pe.2) * listProdSigma xs := Nat.mul_lt_mul_of_pos_right hsingle hxs_pos
    exact ⟨Nat.le_of_lt hstrict, fun _ => hstrict⟩

theorem free_pow_sigma_mono :
    ∀ (N : Nat) (l : List (Nat × Nat)),
      (∀ pf ∈ l, IsPrime pf.1 ∧ pf.2 ≤ vp pf.1 N) →
      listProdSigma l * listProdPow (l.map (fun pf => (pf.1, vp pf.1 N))) ≤
        listProdSigma (l.map (fun pf => (pf.1, vp pf.1 N))) * listProdPow l := by
  intro N l
  induction l with
  | nil =>
    intro _
    have h1 : listProdSigma [] = 1 := by decide
    have h2 : listProdPow [] = 1 := by decide
    simp [h1, h2]
  | cons pf xs ih =>
    intro hl
    have hpf := hl pf List.mem_cons_self
    have ih_res := ih (fun z hz => hl z (List.mem_cons_of_mem _ hz))
    have hs := sigma_ratio_mono_pow hpf.1 hpf.2
    simp only [List.map_cons]
    rw [listProdSigma_cons, listProdSigma_cons, listProdPow_cons, listProdPow_cons]
    calc (sigma (pf.1 ^ pf.2) * listProdSigma xs) * (pf.1 ^ vp pf.1 N * listProdPow _)
        = (sigma (pf.1 ^ pf.2) * pf.1 ^ vp pf.1 N) * (listProdSigma xs * listProdPow _) := by
          simp only [Nat.mul_assoc, Nat.mul_left_comm]
      _ ≤ (sigma (pf.1 ^ pf.2) * pf.1 ^ vp pf.1 N) * (listProdSigma _ * listProdPow xs) :=
          Nat.mul_le_mul_left _ ih_res
      _ = (listProdSigma _ * listProdPow xs) * (sigma (pf.1 ^ pf.2) * pf.1 ^ vp pf.1 N) :=
          Nat.mul_comm _ _
      _ ≤ (listProdSigma _ * listProdPow xs) * (sigma (pf.1 ^ vp pf.1 N) * pf.1 ^ pf.2) :=
          Nat.mul_le_mul_left _ hs
      _ = (sigma (pf.1 ^ vp pf.1 N) * listProdSigma _) * (pf.1 ^ pf.2 * listProdPow xs) := by
          simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]

theorem sigma_prime_pow_dvd_sigma {N p : Nat} (hN_pos : N > 0) (hp : IsPrime p) (_hpN : p ∣ N) :
    sigma (p ^ vp p N) ∣ sigma N := by
  have hp2 := hp.1
  have hvp := vp_pow_dvd p N hp2 hN_pos
  let m := N / p ^ vp p N
  have hm : p ^ vp p N * m = N := Nat.mul_div_cancel' hvp.1
  have hcop : Nat.gcd p m = 1 := by
    rcases hp.2 _ (Nat.gcd_dvd_left p m) with h1 | hpeq
    · exact h1
    · exfalso; apply hvp.2
      change p ∣ m; rw [← hpeq]; exact Nat.gcd_dvd_right p m
  have hcop_e := Nat.Coprime.pow_left (vp p N) hcop
  refine ⟨sigma m, ?_⟩
  calc sigma N = sigma (p ^ vp p N * m) := by rw [hm]
    _ = sigma (p ^ vp p N) * sigma m := sigma_mul_coprime _ _ hcop_e

theorem sigma_prime_pow_mod_base {p e : Nat} (hp : IsPrime p) (_he : e ≥ 1) :
    sigma (p ^ e) % p = 1 := by
  have hp2 := hp.1
  have hm := sigma_prime_pow_mul_sub p e hp
  have hp_dvd : p ∣ p ^ (e + 1) := dvd_self_pow_pos (by omega)
  have h0 : p ^ (e + 1) % p = 0 := Nat.mod_eq_zero_of_dvd hp_dvd
  have hsum : p ^ (e + 1) + sigma (p ^ e) = p * sigma (p ^ e) + 1 := by
    have : (p - 1) + 1 = p := by omega
    calc p ^ (e + 1) + sigma (p ^ e)
        = ((p - 1) * sigma (p ^ e) + 1) + sigma (p ^ e) := by rw [hm]
      _ = ((p - 1) * sigma (p ^ e) + sigma (p ^ e)) + 1 := by omega
      _ = ((p - 1) + 1) * sigma (p ^ e) + 1 := by rw [Nat.add_mul, Nat.one_mul]
      _ = p * sigma (p ^ e) + 1 := by rw [this]
  have hmod1 : (p ^ (e + 1) + sigma (p ^ e)) % p = sigma (p ^ e) % p := by
    rw [Nat.add_mod, h0, Nat.zero_add, Nat.mod_mod]
  have hmod2 : (p * sigma (p ^ e) + 1) % p = 1 := by
    rw [Nat.add_mod, Nat.mul_mod_right, Nat.zero_add, Nat.mod_mod, Nat.mod_eq_of_lt hp2]
  calc sigma (p ^ e) % p
      = (p ^ (e + 1) + sigma (p ^ e)) % p := hmod1.symm
    _ = (p * sigma (p ^ e) + 1) % p := by rw [hsum]
    _ = 1 := hmod2

theorem sigma_mod_of_mod_eq1 {p e q : Nat} (hp : IsPrime p) (hpq : p % q = 1) :
    sigma (p ^ e) % q = (e + 1) % q := by
  rw [sigma_prime_pow p e hp]
  clear hp
  induction e with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
    have hpow : (p ^ (k + 1)) % q = 1 % q := by
      rw [pow_mod_base, hpq, Nat.one_pow]
    rw [Nat.add_mod, ih, hpow, ← Nat.add_mod]

theorem exactOrder_of_checkPrattFacs {p q ord : Nat} {facs : List (Nat × Nat × PrattCert)}
    (hq : IsPrime q) (hndvd : ¬ (q ∣ p)) (hord_pos : ord ≥ 1)
    (hpow : powMod p ord q = 1) (hfacs : checkPrattFacs q p facs 1 ord = true) :
    minOrder p q = ord := by
  have hq2 := hq.1
  have hfermat : p ^ (q - 1) % q = 1 := fermat_little hq hndvd
  let k := minOrder p q
  have hspec := minOrder_spec hq2 hfermat
  rw [powMod_eq] at hpow
  have hk_dvd : k ∣ ord := minOrder_dvd_of_pow_mod_one hq2 hfermat hpow
  have hrec : ∀ (c : PrattCert) (n : Nat), checkPratt n c = true → IsPrime n := fun c n h =>
    isPrime_of_checkPratt h
  have hfacs_res := checkPrattFacs_props q p facs (fun r m rc _ hchk => hrec rc r hchk) 1 ord hfacs
  by_cases hlt : k < ord
  · exfalso
    rcases hk_dvd with ⟨t, ht⟩
    have ht2 : t ≥ 2 := by
      by_cases ht0 : t = 0
      · subst ht0; simp at ht; omega
      · by_cases ht1 : t = 1
        · subst ht1; omega
        · omega
    let r := minDiv t
    have hr_spec := minDiv_spec ht2
    have hrt : r ∣ t := hr_spec.2.1
    have hr_ord : r ∣ ord := Nat.dvd_trans hrt ⟨k, by rw [Nat.mul_comm, ht]⟩
    rcases hfacs_res.2 r hr_spec.1 hr_ord with hr1 | ⟨r', m, rc, _, _, hrr', hpow_ne⟩
    · have := Nat.eq_one_of_dvd_one hr1
      have := hr_spec.1.1; omega
    · subst hrr'
      rcases hrt with ⟨s, hs⟩
      have hr_pos : r > 0 := by have := hr_spec.1.1; omega
      have hdiv_r : ord / r = k * s := by
        have hmul_eq : ord = r * (k * s) := by
          calc ord = k * t := ht
            _ = k * (r * s) := by rw [hs]
            _ = r * (k * s) := by rw [Nat.mul_left_comm]
        rw [hmul_eq]
        exact Nat.mul_div_cancel_left (k * s) hr_pos
      have hp_mod : p ^ (ord / r) % q = 1 := by
        rw [hdiv_r, Nat.pow_mul, pow_mod_base]
        have hk1 : p ^ k % q = 1 := hspec.2.2.1
        change (p ^ k % q) ^ s % q = 1
        rw [hk1, Nat.one_pow, Nat.mod_eq_of_lt hq2]
      rw [powMod_eq] at hpow_ne
      exact hpow_ne hp_mod
  · have hle : k ≤ ord := Nat.le_of_dvd hord_pos hk_dvd
    omega

def actualPe (N : Nat) (l : List (Nat × Nat)) : List (Nat × Nat) :=
  l.map (fun pf => (pf.1, vp pf.1 N))

def knownKeys (st : CertState) : List Nat :=
  st.fixed.map Prod.fst ++ st.free.map Prod.fst

def remPairs (N : Nat) (st : CertState) : List (Nat × Nat) :=
  (factorList N).filter (fun pe => !(pe.1 ∈ knownKeys st))

structure StateValid (N : Nat) (st : CertState) : Prop where
  omegaEq : st.targetOmega = (factorList N).length
  e5Eq : st.e5 = vp 5 N
  fiveFixed : (5, st.e5) ∈ st.fixed
  cursorPos : st.cursor ≥ 7
  cursorOdd : st.cursor % 2 = 1
  keysNodup : (knownKeys st).Nodup
  fixedProps : ∀ pe ∈ st.fixed, IsPrime pe.1 ∧ pe.1 ∣ N ∧ pe.2 = vp pe.1 N ∧ pe.2 ≥ 2
  freeProps : ∀ pf ∈ st.free, IsPrime pf.1 ∧ pf.1 ∣ N ∧ pf.2 ≥ 2 ∧ pf.2 % 2 = 0 ∧ pf.2 ≤ vp pf.1 N
  remCursor : ∀ p, IsPrime p → p ∣ N → ¬ (p ∈ knownKeys st) → st.cursor ≤ p
  v3Eq : st.v3Fixed = ((st.fixed.filter (fun pe => pe.1 != 5)).map (fun pe => vp 3 (sigma (pe.1 ^ pe.2)))).sum
  v5Eq : st.v5Fixed = ((st.fixed.filter (fun pe => pe.1 != 5)).map (fun pe => vp 5 (sigma (pe.1 ^ pe.2)))).sum
  mod8Eq : st.mod8Fixed = listProdSigma st.fixed % 8
  forbidV5Valid : ∀ w ∈ st.forbidV5, ¬ (5 ∣ sigma (w ^ vp w N))

theorem stateValid_partitions {N : Nat} (hN : IsFriendOf10 N) {st : CertState} (hs : StateValid N st) :
    let full := st.fixed ++ actualPe N st.free ++ remPairs N st
    full.Nodup ∧ (full.map Prod.fst).Nodup ∧ full.length = (factorList N).length ∧
      (∀ pe, pe ∈ full ↔ pe ∈ factorList N) ∧
      st.fixed.length + st.free.length ≤ st.targetOmega ∧
      (st.fixed.length + st.free.length = st.targetOmega → remPairs N st = [] ∧
        ∀ p, IsPrime p → p ∣ N → p ∈ knownKeys st) := by
  intro full
  have hprops := factorList_props N hN.1
  have hfl_fst_nodup : ((factorList N).map Prod.fst).Nodup := by
    have hp := pairwiseLt_map_fst_of_pairwise hprops.2.2.2.1
    exact List.Pairwise.imp Nat.ne_of_lt hp
  have hfl_nodup : (factorList N).Nodup := nodup_of_map_fst hfl_fst_nodup
  have hact_fst : (actualPe N st.free).map Prod.fst = st.free.map Prod.fst := by
    unfold actualPe
    simp [List.map_map, Function.comp_def]
  have hrem_fst_mem : ∀ pe, pe ∈ remPairs N st →
      pe ∈ factorList N ∧ !(pe.1 ∈ knownKeys st) = true := fun pe h => List.mem_filter.mp h
  have hdisj_rem : ∀ x, x ∈ knownKeys st → ∀ y, y ∈ (remPairs N st).map Prod.fst → x ≠ y := by
    intro x hxk y hyr hxy
    subst hxy
    rcases List.mem_map.mp hyr with ⟨pe, hpe, rfl⟩
    have := (hrem_fst_mem pe hpe).2
    simp [hxk] at this
  have hrem_fst_nodup : ((remPairs N st).map Prod.fst).Nodup := by
    have hp := pairwiseLt_map_fst_of_pairwise
      (pairwise_filter (p := fun pe => !(pe.1 ∈ knownKeys st)) hprops.2.2.2.1)
    exact List.Pairwise.imp Nat.ne_of_lt hp
  have hfull_fst : full.map Prod.fst = knownKeys st ++ (remPairs N st).map Prod.fst := by
    simp only [full, List.map_append, hact_fst, knownKeys]
  have hfull_fst_nodup : (full.map Prod.fst).Nodup := by
    rw [hfull_fst]
    exact List.nodup_append.mpr ⟨hs.keysNodup, hrem_fst_nodup, hdisj_rem⟩
  have hfull_nodup : full.Nodup := nodup_of_map_fst hfull_fst_nodup
  have hsub1 : ∀ pe, pe ∈ full → pe ∈ factorList N := by
    intro pe hpe
    rcases List.mem_append.mp hpe with h12 | h3
    · rcases List.mem_append.mp h12 with h1 | h2
      · have hp := hs.fixedProps pe h1
        have hmem := hprops.2.2.2.2 pe.1 hp.1 hp.2.1
        have hpair : pe = (pe.1, vp pe.1 N) := Prod.ext rfl hp.2.2.1
        rwa [hpair]
      · rcases List.mem_map.mp h2 with ⟨pf, hpf, rfl⟩
        have hp := hs.freeProps pf hpf
        exact hprops.2.2.2.2 pf.1 hp.1 hp.2.1
    · exact (hrem_fst_mem pe h3).1
  have hsub2 : ∀ pe, pe ∈ factorList N → pe ∈ full := by
    intro pe hpe
    by_cases hkn : pe.1 ∈ knownKeys st
    · simp only [knownKeys, List.mem_append] at hkn
      rcases hkn with hkf | hkfr
      · rcases List.mem_map.mp hkf with ⟨pe', hpe', hfst⟩
        have hp := hs.fixedProps pe' hpe'
        have hp_orig := hprops.2.2.1 pe hpe
        have hpair : pe = pe' := Prod.ext hfst.symm (by rw [hp_orig.2.2.2, hp.2.2.1, hfst])
        exact List.mem_append_left _ (List.mem_append_left _ (hpair ▸ hpe'))
      · rcases List.mem_map.mp hkfr with ⟨pf, hpf, hfst⟩
        have hp_orig := hprops.2.2.1 pe hpe
        have hpair : pe = (pf.1, vp pf.1 N) := Prod.ext hfst.symm (by rw [hp_orig.2.2.2, hfst])
        exact List.mem_append_left _ (List.mem_append_right _ (List.mem_map.mpr ⟨pf, hpf, hpair.symm⟩))
    · have hb : (!(pe.1 ∈ knownKeys st)) = true := by simp [hkn]
      exact List.mem_append_right _ (List.mem_filter.mpr ⟨hpe, hb⟩)
  have hiff : ∀ pe, pe ∈ full ↔ pe ∈ factorList N := fun pe => ⟨hsub1 pe, hsub2 pe⟩
  have hlen1 : full.length ≤ (factorList N).length :=
    length_le_of_nodup_subset hfull_nodup (fun pe h => hsub1 pe h)
  have hlen2 : (factorList N).length ≤ full.length :=
    length_le_of_nodup_subset hfl_nodup (fun pe h => hsub2 pe h)
  have hlen_eq : full.length = (factorList N).length := Nat.le_antisymm hlen1 hlen2
  have hused_le : st.fixed.length + st.free.length ≤ st.targetOmega := by
    have hact_len : (actualPe N st.free).length = st.free.length := List.length_map _
    have hfull_len : full.length = st.fixed.length + st.free.length + (remPairs N st).length := by
      dsimp only [full]
      rw [List.length_append, List.length_append, hact_len]
    have := hs.omegaEq
    omega
  refine ⟨hfull_nodup, hfull_fst_nodup, hlen_eq, hiff, hused_le, ?_⟩
  intro heq
  have hact_len : (actualPe N st.free).length = st.free.length := List.length_map _
  have hfull_len : full.length = st.fixed.length + st.free.length + (remPairs N st).length := by
    dsimp only [full]
    rw [List.length_append, List.length_append, hact_len]
  have := hs.omegaEq
  have hrem0 : (remPairs N st).length = 0 := by omega
  have hrem_nil : remPairs N st = [] := List.eq_nil_of_length_eq_zero hrem0
  refine ⟨hrem_nil, ?_⟩
  intro p hp hpN
  have hmem := hprops.2.2.2.2 p hp hpN
  have hmem_full := hsub2 (p, vp p N) hmem
  rcases List.mem_append.mp hmem_full with h12 | h3
  · rcases List.mem_append.mp h12 with h1 | h2
    · exact List.mem_append_left _ (List.mem_map.mpr ⟨(p, vp p N), h1, rfl⟩)
    · rcases List.mem_map.mp h2 with ⟨pf, hpf, hpair⟩
      have hfst : pf.1 = p := (congrArg Prod.fst hpair)
      exact List.mem_append_right _ (List.mem_map.mpr ⟨pf, hpf, hfst⟩)
  · rw [hrem_nil] at h3; cases h3

theorem prod_partition_eq {N : Nat} (hN : IsFriendOf10 N) {st : CertState} (hs : StateValid N st) :
    listProdPow st.fixed * listProdPow (actualPe N st.free) * listProdPow (remPairs N st) = N ∧
    listProdSigma st.fixed * listProdSigma (actualPe N st.free) * listProdSigma (remPairs N st) = sigma N := by
  have hprops := factorList_props N hN.1
  have hfl_nodup : (factorList N).Nodup :=
    nodup_of_map_fst (List.Pairwise.imp Nat.ne_of_lt (pairwiseLt_map_fst_of_pairwise hprops.2.2.2.1))
  have hp := stateValid_partitions hN hs
  let full := st.fixed ++ actualPe N st.free ++ remPairs N st
  have hpow : listProdPow full = listProdPow (factorList N) := by
    unfold listProdPow
    exact foldl_mul_eq_of_nodup_subset_len (fun pe => pe.1 ^ pe.2)
      hp.1 hfl_nodup hp.2.2.1 (fun x hx => (hp.2.2.2.1 x).mp hx)
  have hsig : listProdSigma full = listProdSigma (factorList N) := by
    unfold listProdSigma
    exact foldl_mul_eq_of_nodup_subset_len (fun pe => sigma (pe.1 ^ pe.2))
      hp.1 hfl_nodup hp.2.2.1 (fun x hx => (hp.2.2.2.1 x).mp hx)
  rw [hprops.1] at hpow
  rw [hprops.2.1] at hsig
  dsimp only [full] at hpow hsig
  rw [listProdPow_append, listProdPow_append] at hpow
  rw [listProdSigma_append, listProdSigma_append] at hsig
  exact ⟨hpow, hsig⟩

theorem fixed_pairs_prime {N : Nat} {st : CertState} (hs : StateValid N st) :
    ∀ pe ∈ st.fixed, IsPrime pe.1 := fun pe h => (hs.fixedProps pe h).1

theorem free_pairs_prime {N : Nat} {st : CertState} (hs : StateValid N st) :
    ∀ pf ∈ st.free, IsPrime pf.1 := fun pf h => (hs.freeProps pf h).1

theorem listProdSigma_actualPe_pos {N : Nat} {st : CertState} (hs : StateValid N st) :
    listProdSigma (actualPe N st.free) ≥ 1 := by
  have hgen : ∀ l : List (Nat × Nat), (∀ pf ∈ l, IsPrime pf.1) → listProdSigma (actualPe N l) ≥ 1 := by
    intro l hl
    induction l with
    | nil => simp [actualPe]; decide
    | cons pf xs ih =>
      simp only [actualPe, List.map_cons]
      rw [listProdSigma_cons]
      have hpf := hl pf List.mem_cons_self
      have hsy : sigma (pf.1 ^ vp pf.1 N) > 0 := by
        rw [sigma_prime_pow pf.1 (vp pf.1 N) hpf]
        have hm : 1 ∈ (List.range (vp pf.1 N + 1)).map (fun i => pf.1 ^ i) :=
          List.mem_map.mpr ⟨0, List.mem_range.mpr (Nat.zero_lt_succ _), Nat.pow_zero _⟩
        exact Nat.lt_of_lt_of_le (by decide : 0 < 1) (le_sum_of_mem hm)
      exact Nat.mul_pos hsy (ih (fun z hz => hl z (List.mem_cons_of_mem _ hz)))
  exact hgen st.free (free_pairs_prime hs)

theorem listProdSigma_rem_pos {N : Nat} (hN : IsFriendOf10 N) {st : CertState} :
    listProdSigma (remPairs N st) ≥ 1 := by
  have hprops := factorList_props N hN.1
  have hgen : ∀ l : List (Nat × Nat), (∀ pe ∈ l, IsPrime pe.1) → listProdSigma l ≥ 1 := by
    intro l hl
    induction l with
    | nil => decide
    | cons pe xs ih =>
      rw [listProdSigma_cons]
      have hpe := hl pe List.mem_cons_self
      have hsy : sigma (pe.1 ^ pe.2) > 0 := by
        rw [sigma_prime_pow pe.1 pe.2 hpe]
        have hm : 1 ∈ (List.range (pe.2 + 1)).map (fun i => pe.1 ^ i) :=
          List.mem_map.mpr ⟨0, List.mem_range.mpr (Nat.zero_lt_succ _), Nat.pow_zero _⟩
        exact Nat.lt_of_lt_of_le (by decide : 0 < 1) (le_sum_of_mem hm)
      exact Nat.mul_pos hsy (ih (fun z hz => hl z (List.mem_cons_of_mem _ hz)))
  exact hgen (remPairs N st) (fun pe hpe => (hprops.2.2.1 pe (List.mem_filter.mp hpe).1).1)

theorem listProdPow_list_pos {l : List (Nat × Nat)} (hl : ∀ pe ∈ l, IsPrime pe.1) :
    listProdPow l ≥ 1 := by
  induction l with
  | nil => decide
  | cons pe xs ih =>
    rw [listProdPow_cons]
    have hp2 := (hl pe List.mem_cons_self).1
    exact Nat.mul_pos (Nat.pow_pos (by omega)) (ih (fun z hz => hl z (List.mem_cons_of_mem _ hz)))

theorem listProdSub1_list_pos {l : List (Nat × Nat)} (hl : ∀ pe ∈ l, IsPrime pe.1) :
    listProdSub1 l ≥ 1 := by
  induction l with
  | nil => decide
  | cons pe xs ih =>
    rw [listProdSub1_cons]
    have hp2 := (hl pe List.mem_cons_self).1
    exact Nat.mul_pos (by omega) (ih (fun z hz => hl z (List.mem_cons_of_mem _ hz)))

theorem vp_sigma_friend_3 {N : Nat} (hN : IsFriendOf10 N) :
    vp 3 (sigma N) = 2 := by
  have h5_sig : sigma N > 0 := by
    have := hN.2.2; have := hN.1; omega
  have h3N0 : vp 3 N = 0 := by
    have hndvd := friend_not_div_three hN
    exact (vp_unique prime_three hN.1 (by simp) (by simp [hndvd])).symm
  have h9N : vp 3 (9 * N) = 2 := by
    have h9 : (9 : Nat) = 3 ^ 2 := by decide
    rw [h9, vp_mul prime_three (by decide) hN.1, h3N0]
    have hv : vp 3 (3 ^ 2) = 2 := (vp_unique prime_three (by decide) (Nat.dvd_refl _) (by decide)).symm
    omega
  have h5_vp : vp 3 (5 * sigma N) = vp 3 (sigma N) := by
    rw [vp_mul prime_three (by decide) h5_sig]
    have hv : vp 3 5 = 0 := (vp_unique prime_three (by decide) (by simp) (by decide)).symm
    omega
  rw [← hN.2.2] at h9N
  omega

theorem vp_sigma_friend_5 {N : Nat} (hN : IsFriendOf10 N) :
    vp 5 (sigma N) = vp 5 N - 1 := by
  have h5_sig : sigma N > 0 := by
    have := hN.2.2; have := hN.1; omega
  have h5_dvd : 5 ∣ N := friend_div_five hN
  have he5_ge2 : vp 5 N ≥ 2 := by
    have hmem := (factorList_props N hN.1).2.2.2.2 5 prime_five h5_dvd
    exact (friend_factor_even hN hmem).2
  have h9N : vp 5 (9 * N) = vp 5 N := by
    rw [vp_mul prime_five (by decide) hN.1]
    have hv : vp 5 9 = 0 := (vp_unique prime_five (by decide) (by simp) (by decide)).symm
    omega
  have h5_vp : vp 5 (5 * sigma N) = 1 + vp 5 (sigma N) := by
    rw [vp_mul prime_five (by decide) h5_sig]
    have hv : vp 5 5 = 1 := (vp_unique prime_five (by decide) (by decide) (by decide)).symm
    omega
  rw [← hN.2.2] at h9N
  omega

theorem vp_sigma_of_prime_lists {q : Nat} (hq : IsPrime q) :
    ∀ l : List (Nat × Nat), (∀ pe ∈ l, IsPrime pe.1) →
      vp q (listProdSigma l) = (l.map (fun pe => vp q (sigma (pe.1 ^ pe.2)))).sum := by
  intro l hl
  induction l with
  | nil =>
    have hs : listProdSigma [] = 1 := by decide
    have hv : vp q 1 = 0 := by
      have hq2 := hq.1
      exact (vp_unique hq (by decide) (by simp) (fun hd => by
        have := Nat.eq_one_of_dvd_one (by simpa using hd); omega)).symm
    simp [hs, hv]
  | cons pe xs ih =>
    have hpe := hl pe List.mem_cons_self
    have hsy : sigma (pe.1 ^ pe.2) > 0 := by
      rw [sigma_prime_pow pe.1 pe.2 hpe]
      have hm : 1 ∈ (List.range (pe.2 + 1)).map (fun i => pe.1 ^ i) :=
        List.mem_map.mpr ⟨0, List.mem_range.mpr (Nat.zero_lt_succ _), Nat.pow_zero _⟩
      exact Nat.lt_of_lt_of_le (by decide : 0 < 1) (le_sum_of_mem hm)
    have hxs_pos := listProdSigma_rem_pos_aux xs (fun z hz => hl z (List.mem_cons_of_mem _ hz))
    rw [listProdSigma_cons, vp_mul hq hsy hxs_pos, ih (fun z hz => hl z (List.mem_cons_of_mem _ hz))]
    simp
where
  listProdSigma_rem_pos_aux : ∀ l : List (Nat × Nat), (∀ pe ∈ l, IsPrime pe.1) → listProdSigma l ≥ 1
    | [], _ => by decide
    | pe :: xs, hl => by
      rw [listProdSigma_cons]
      have hpe := hl pe List.mem_cons_self
      have hsy : sigma (pe.1 ^ pe.2) > 0 := by
        rw [sigma_prime_pow pe.1 pe.2 hpe]
        have hm : 1 ∈ (List.range (pe.2 + 1)).map (fun i => pe.1 ^ i) :=
          List.mem_map.mpr ⟨0, List.mem_range.mpr (Nat.zero_lt_succ _), Nat.pow_zero _⟩
        exact Nat.lt_of_lt_of_le (by decide : 0 < 1) (le_sum_of_mem hm)
      exact Nat.mul_pos hsy (listProdSigma_rem_pos_aux xs (fun z hz => hl z (List.mem_cons_of_mem _ hz)))

theorem vp_fixed_le_sum (q : Nat) (l : List (Nat × Nat)) :
    ((l.filter (fun pe => pe.1 != 5)).map (fun pe => vp q (sigma (pe.1 ^ pe.2)))).sum ≤
      (l.map (fun pe => vp q (sigma (pe.1 ^ pe.2)))).sum := by
  induction l with
  | nil => simp
  | cons pe xs ih =>
    simp only [List.filter_cons, List.map_cons, List.sum_cons]
    by_cases hb : (pe.1 != 5) = true
    · simp only [hb, ↓reduceIte, List.map_cons, List.sum_cons]; omega
    · simp only [hb, Bool.false_eq_true, ↓reduceIte]; omega

theorem ubPrune_sound {N : Nat} (hN : IsFriendOf10 N) {st : CertState} (hs : StateValid N st)
    {remBounds : List Nat} {wits : List (Nat × Nat)}
    (hchk : (let used := st.fixed.length + st.free.length
      if used > st.targetOmega then false
      else
        let rem := st.targetOmega - used
        let known := st.fixed.map Prod.fst ++ st.free.map Prod.fst
        checkUbBounds st.cursor rem remBounds known wits &&
          let num := listProdSigFixed st.fixed * listProdPList st.free * prodNat remBounds
          let den := listProdPowList st.fixed * listProdSub1List st.free * prodSub1Nat remBounds
          if st.free.isEmpty && remBounds.isEmpty then decide (5 * num < 9 * den)
          else decide (5 * num ≤ 9 * den)) = true) :
    False := by
  have hp := stateValid_partitions hN hs
  have hused_le := hp.2.2.2.2.1
  have hnot_gt : ¬ (st.fixed.length + st.free.length > st.targetOmega) := by omega
  simp only [hnot_gt, ↓reduceIte, Bool.and_eq_true] at hchk
  rcases hchk with ⟨hub, hineq⟩
  unfold checkUbBounds at hub
  simp only [Bool.and_eq_true, beq_iff_eq] at hub
  rcases hub with ⟨⟨⟨hlen_rb, hpw_rb⟩, hall_rb⟩, hlast⟩
  have hpw_rb' : remBounds.Pairwise (· < ·) := pairwiseLtNat_iff.mp hpw_rb
  have hall_rb' : ∀ b ∈ remBounds, b ≥ st.cursor ∧ ¬ (b ∈ knownKeys st) := by
    intro b hb
    have ha := List.all_eq_true.mp hall_rb b hb
    rcases Bool.and_eq_true _ _ |>.mp ha with ⟨ha1, ha2⟩
    refine ⟨decide_eq_true_eq.mp ha1, fun h => ?_⟩
    simp [knownKeys] at h ha2
    rcases h with ⟨x, hx⟩ | ⟨x, hx⟩
    · exact ha2.1 x hx
    · exact ha2.2 x hx
  have hb_ge2 : ∀ b ∈ remBounds, b ≥ 2 := fun b hb => by
    have := (hall_rb' b hb).1; have := hs.cursorPos; omega
  have hpart := prod_partition_eq hN hs
  have hact_prime : ∀ pe ∈ actualPe N st.free, IsPrime pe.1 ∧ pe.2 ≥ 1 := by
    intro pe hpe
    rcases List.mem_map.mp hpe with ⟨pf, hpf, rfl⟩
    have hq := hs.freeProps pf hpf
    exact ⟨hq.1, by omega⟩
  have hfree_lt := prod_sigma_sub1_le (actualPe N st.free) hact_prime
  have hfree_p : listProdP (actualPe N st.free) = listProdP st.free := by
    unfold listProdP actualPe
    have hgen : ∀ (l : List (Nat × Nat)) (init : Nat),
        (l.map (fun pf => (pf.1, vp pf.1 N))).foldl (fun acc pe => acc * pe.1) init =
          l.foldl (fun acc pe => acc * pe.1) init := by
      intro l init
      induction l generalizing init with
      | nil => rfl
      | cons x xs ih => simp only [List.map_cons, List.foldl_cons]; exact ih _
    exact hgen st.free 1
  have hfree_sub1 : listProdSub1 (actualPe N st.free) = listProdSub1 st.free := by
    unfold listProdSub1 actualPe
    have hgen : ∀ (l : List (Nat × Nat)) (init : Nat),
        (l.map (fun pf => (pf.1, vp pf.1 N))).foldl (fun acc pe => acc * (pe.1 - 1)) init =
          l.foldl (fun acc pe => acc * (pe.1 - 1)) init := by
      intro l init
      induction l generalizing init with
      | nil => rfl
      | cons x xs ih => simp only [List.map_cons, List.foldl_cons]; exact ih _
    exact hgen st.free 1
  rw [hfree_p, hfree_sub1] at hfree_lt
  have hprops := factorList_props N hN.1
  have hrem_prime : ∀ pe ∈ remPairs N st, IsPrime pe.1 ∧ pe.2 ≥ 1 := fun pe h =>
    ⟨(hprops.2.2.1 pe (List.mem_filter.mp h).1).1, (hprops.2.2.1 pe (List.mem_filter.mp h).1).2.1⟩
  have hrem_sig := prod_sigma_sub1_le (remPairs N st) hrem_prime
  have hrem_embed : prodSub1Nat remBounds * listProdP (remPairs N st) ≤
      prodNat remBounds * listProdSub1 (remPairs N st) := by
    rw [← listProd_sub1_eq_listProdSub1, ← listProd_fst_eq_listProdP]
    cases hgl : remBounds.getLast? with
    | none =>
      have hrb_nil : remBounds = [] := List.getLast?_eq_none_iff.mp hgl
      have hrem_nil : remPairs N st = [] := by
        have := hp.2.2.1
        have hact_len : (actualPe N st.free).length = st.free.length := List.length_map _
        rw [List.length_append, List.length_append, hact_len] at this
        have := hs.omegaEq
        rw [hrb_nil, List.length_nil] at hlen_rb
        exact List.eq_nil_of_length_eq_zero (by omega)
      rw [hrb_nil, hrem_nil]
      simp [prodNat, prodSub1Nat, listProd]
    | some last =>
      rw [hgl] at hlast
      have hpw_rem : ((remPairs N st).map Prod.fst).Pairwise (· < ·) := by
        unfold remPairs
        exact pairwiseLt_map_fst_of_pairwise (pairwise_filter hprops.2.2.2.1)
      have hlen_rem : remBounds.length = ((remPairs N st).map Prod.fst).length := by
        have := hp.2.2.1
        have hact_len : (actualPe N st.free).length = st.free.length := List.length_map _
        rw [List.length_append, List.length_append, hact_len] at this
        have := hs.omegaEq
        rw [List.length_map]
        omega
      have hblast : ∀ b ∈ remBounds, b ≤ last := by
        intro b hb
        have := List.getLast?_eq_some_iff.mp hgl
        rcases this with ⟨pref, hpref⟩
        rw [hpref] at hpw_rb' hb
        rcases List.mem_append.mp hb with hbp | hbl
        · have hd := (List.pairwise_append.mp hpw_rb').2.2 b hbp last List.mem_cons_self
          omega
        · simp only [List.mem_singleton] at hbl; omega
      have hrange_sound := checkRangeComp_sound hs.cursorOdd hlast
      have hsub_rem : ∀ r ∈ (remPairs N st).map Prod.fst, r ≤ last → r ∈ remBounds := by
        intro r hr hrl
        rcases List.mem_map.mp hr with ⟨pe, hpe, rfl⟩
        have hpe_fl := (List.mem_filter.mp hpe).1
        have hnot_kn : ¬ (pe.1 ∈ knownKeys st) := by
          have hb := (List.mem_filter.mp hpe).2
          simpa using hb
        have hpe_p := hprops.2.2.1 pe hpe_fl
        have hpe_dvd : pe.1 ∣ N := Nat.dvd_trans (dvd_self_pow_pos hpe_p.2.1) hpe_p.2.2.1
        have hpe_cur : st.cursor ≤ pe.1 := hs.remCursor pe.1 hpe_p.1 hpe_dvd hnot_kn
        have hpe_odd : pe.1 % 2 = 1 := by
          have := hs.cursorPos
          rcases Nat.mod_two_eq_zero_or_one pe.1 with he | ho
          · exfalso
            have hd2 : 2 ∣ pe.1 := Nat.dvd_of_mod_eq_zero he
            rcases hpe_p.1.2 2 hd2 with h1' | h2' <;> omega
          · exact ho
        have hin := hrange_sound pe.1 hpe_cur (by omega) hpe_p.1 hpe_odd
        rcases List.mem_append.mp hin with hk | hrb
        · exact absurd hk hnot_kn
        · exact hrb
      exact pairwiseLt_embed hpw_rb' hpw_rem hlen_rem hb_ge2 hblast hsub_rem
  have hrem_sub1_pos : listProdSub1 (remPairs N st) ≥ 1 :=
    listProdSub1_list_pos (fun pe h => (hrem_prime pe h).1)
  have hrem_pow_pos : listProdPow (remPairs N st) ≥ 1 :=
    listProdPow_list_pos (fun pe h => (hrem_prime pe h).1)
  have hrem_bnd_mul :
      (listProdSigma (remPairs N st) * prodSub1Nat remBounds) * listProdSub1 (remPairs N st) ≤
      (listProdPow (remPairs N st) * prodNat remBounds) * listProdSub1 (remPairs N st) ∧
      (remBounds ≠ [] →
        (listProdSigma (remPairs N st) * prodSub1Nat remBounds) * listProdSub1 (remPairs N st) <
        (listProdPow (remPairs N st) * prodNat remBounds) * listProdSub1 (remPairs N st)) := by
    have hpb_pos : prodSub1Nat remBounds ≥ 1 := prodSub1Nat_pos hb_ge2
    have hmul_le : (listProdSigma (remPairs N st) * prodSub1Nat remBounds) * listProdSub1 (remPairs N st) ≤
        (listProdPow (remPairs N st) * prodNat remBounds) * listProdSub1 (remPairs N st) := by
      calc (listProdSigma (remPairs N st) * prodSub1Nat remBounds) * listProdSub1 (remPairs N st)
          = (listProdSigma (remPairs N st) * listProdSub1 (remPairs N st)) * prodSub1Nat remBounds :=
            Nat.mul_right_comm _ _ _
        _ ≤ (listProdPow (remPairs N st) * listProdP (remPairs N st)) * prodSub1Nat remBounds :=
            Nat.mul_le_mul_right _ hrem_sig.1
        _ = listProdPow (remPairs N st) * (prodSub1Nat remBounds * listProdP (remPairs N st)) := by
            rw [Nat.mul_assoc, Nat.mul_comm (listProdP (remPairs N st)) (prodSub1Nat remBounds)]
        _ ≤ listProdPow (remPairs N st) * (prodNat remBounds * listProdSub1 (remPairs N st)) :=
            Nat.mul_le_mul_left _ hrem_embed
        _ = (listProdPow (remPairs N st) * prodNat remBounds) * listProdSub1 (remPairs N st) := by
            rw [← Nat.mul_assoc]
    refine ⟨hmul_le, ?_⟩
    intro hne
    have hrem_ne : remPairs N st ≠ [] := by
      intro heq
      have := hp.2.2.1
      have hact_len : (actualPe N st.free).length = st.free.length := List.length_map _
      rw [List.length_append, List.length_append, hact_len, heq, List.length_nil] at this
      have := hs.omegaEq
      cases remBounds with
      | nil => exact hne rfl
      | cons _ _ => simp only [List.length_cons] at hlen_rb; omega
    have hstrict := hrem_sig.2 hrem_ne
    calc (listProdSigma (remPairs N st) * prodSub1Nat remBounds) * listProdSub1 (remPairs N st)
        = (listProdSigma (remPairs N st) * listProdSub1 (remPairs N st)) * prodSub1Nat remBounds :=
          Nat.mul_right_comm _ _ _
      _ < (listProdPow (remPairs N st) * listProdP (remPairs N st)) * prodSub1Nat remBounds :=
          Nat.mul_lt_mul_of_pos_right hstrict hpb_pos
      _ = listProdPow (remPairs N st) * (prodSub1Nat remBounds * listProdP (remPairs N st)) := by
          rw [Nat.mul_assoc, Nat.mul_comm (listProdP (remPairs N st)) (prodSub1Nat remBounds)]
      _ ≤ listProdPow (remPairs N st) * (prodNat remBounds * listProdSub1 (remPairs N st)) :=
          Nat.mul_le_mul_left _ hrem_embed
      _ = (listProdPow (remPairs N st) * prodNat remBounds) * listProdSub1 (remPairs N st) := by
          rw [← Nat.mul_assoc]
  have hrem_le : listProdSigma (remPairs N st) * prodSub1Nat remBounds ≤
      listProdPow (remPairs N st) * prodNat remBounds :=
    Nat.le_of_mul_le_mul_right hrem_bnd_mul.1 hrem_sub1_pos
  have hfix_sig_eq : listProdSigFixed st.fixed = listProdSigma st.fixed :=
    listProdSigFixed_eq (fixed_pairs_prime hs)
  have hfix_pow_eq : listProdPowList st.fixed = listProdPow st.fixed := rfl
  have hfree_p_eq : listProdPList st.free = listProdP st.free := rfl
  have hfree_sub1_eq : listProdSub1List st.free = listProdSub1 st.free := rfl
  let num := listProdSigFixed st.fixed * listProdPList st.free * prodNat remBounds
  let den := listProdPowList st.fixed * listProdSub1List st.free * prodSub1Nat remBounds
  have hden_pos : den ≥ 1 := by
    dsimp [den]
    rw [hfix_pow_eq, hfree_sub1_eq]
    exact Nat.mul_pos
      (Nat.mul_pos (listProdPow_list_pos (fixed_pairs_prime hs)) (listProdSub1_list_pos (free_pairs_prime hs)))
      (prodSub1Nat_pos hb_ge2)
  have hfix_sig_pos : listProdSigma st.fixed ≥ 1 := by
    have hgen : ∀ l : List (Nat × Nat), (∀ pe ∈ l, IsPrime pe.1) → listProdSigma l ≥ 1 := by
      intro l hl
      induction l with
      | nil => decide
      | cons x xs ih =>
        rw [listProdSigma_cons]
        have hx := hl x List.mem_cons_self
        have hsy : sigma (x.1 ^ x.2) > 0 := by
          rw [sigma_prime_pow x.1 x.2 hx]
          have hm : 1 ∈ (List.range (x.2 + 1)).map (fun i => x.1 ^ i) :=
            List.mem_map.mpr ⟨0, List.mem_range.mpr (Nat.zero_lt_succ _), Nat.pow_zero _⟩
          exact Nat.lt_of_lt_of_le (by decide : 0 < 1) (le_sum_of_mem hm)
        exact Nat.mul_pos hsy (ih (fun z hz => hl z (List.mem_cons_of_mem _ hz)))
    exact hgen st.fixed (fixed_pairs_prime hs)
  have hfix_pow_pos : listProdPow st.fixed ≥ 1 := listProdPow_list_pos (fixed_pairs_prime hs)
  have heq_lhs : sigma N * den =
      (listProdSigma st.fixed * listProdPow st.fixed) *
      (listProdSigma (actualPe N st.free) * listProdSub1 st.free) *
      (listProdSigma (remPairs N st) * prodSub1Nat remBounds) := by
    dsimp [den]
    rw [hfix_pow_eq, hfree_sub1_eq]
    conv => lhs; lhs; rw [← hpart.2]
    simp only [Nat.mul_assoc, Nat.mul_left_comm]
  have heq_rhs : N * num =
      (listProdSigma st.fixed * listProdPow st.fixed) *
      (listProdPow (actualPe N st.free) * listProdP st.free) *
      (listProdPow (remPairs N st) * prodNat remBounds) := by
    dsimp [num]
    rw [hfix_sig_eq, hfree_p_eq]
    conv => lhs; lhs; rw [← hpart.1]
    simp only [Nat.mul_assoc, Nat.mul_left_comm]
  have hfix_pp_pos : listProdSigma st.fixed * listProdPow st.fixed ≥ 1 :=
    Nat.mul_pos hfix_sig_pos hfix_pow_pos
  have hrem_rhs_pos : listProdPow (remPairs N st) * prodNat remBounds ≥ 1 :=
    Nat.mul_pos hrem_pow_pos (prodNat_pos (fun b hb => by have := hb_ge2 b hb; omega))
  by_cases hfe : st.free = []
  · by_cases hrbe : remBounds = []
    · have hf1 : st.free.isEmpty = true := by rw [hfe]; rfl
      have hb1 : remBounds.isEmpty = true := by rw [hrbe]; rfl
      rw [hf1, hb1] at hineq
      simp only [and_self, ↓reduceIte, decide_eq_true_eq] at hineq
      have hsig_le_num : sigma N * den ≤ N * num := by
        rw [heq_lhs, heq_rhs]
        exact Nat.mul_le_mul (Nat.mul_le_mul_left _ hfree_lt.1) hrem_le
      have hmul_9 : 9 * N * den < 9 * N * den := by
        calc 9 * N * den = (5 * sigma N) * den := by rw [hN.2.2]
          _ = 5 * (sigma N * den) := Nat.mul_assoc 5 (sigma N) den
          _ ≤ 5 * (N * num) := Nat.mul_le_mul_left 5 hsig_le_num
          _ = N * (5 * num) := Nat.mul_left_comm 5 N num
          _ < N * (9 * den) := Nat.mul_lt_mul_of_pos_left hineq hN.1
          _ = 9 * N * den := by rw [Nat.mul_left_comm, ← Nat.mul_assoc]
      omega
    · have hrb_emp : remBounds.isEmpty = false := by
        cases h : remBounds with | nil => exact absurd h hrbe | cons _ _ => rfl
      rw [hrb_emp] at hineq
      simp only [Bool.false_eq_true, and_false, ↓reduceIte, decide_eq_true_eq] at hineq
      have hrem_lt : listProdSigma (remPairs N st) * prodSub1Nat remBounds <
          listProdPow (remPairs N st) * prodNat remBounds :=
        Nat.lt_of_mul_lt_mul_right (hrem_bnd_mul.2 hrbe)
      have h1 : (listProdSigma st.fixed * listProdPow st.fixed) *
          (listProdSigma (actualPe N st.free) * listProdSub1 st.free) ≤
          (listProdSigma st.fixed * listProdPow st.fixed) *
          (listProdPow (actualPe N st.free) * listProdP st.free) :=
        Nat.mul_le_mul_left _ hfree_lt.1
      have hpos_m : (listProdSigma st.fixed * listProdPow st.fixed) *
          (listProdSigma (actualPe N st.free) * listProdSub1 st.free) ≥ 1 := by
        have hsub_pos : listProdSub1 st.free ≥ 1 := listProdSub1_list_pos (free_pairs_prime hs)
        exact Nat.mul_pos hfix_pp_pos (Nat.mul_pos (listProdSigma_actualPe_pos hs) hsub_pos)
      have hsig_lt_num : sigma N * den < N * num := by
        rw [heq_lhs, heq_rhs]
        calc (listProdSigma st.fixed * listProdPow st.fixed) *
              (listProdSigma (actualPe N st.free) * listProdSub1 st.free) *
              (listProdSigma (remPairs N st) * prodSub1Nat remBounds)
            < (listProdSigma st.fixed * listProdPow st.fixed) *
              (listProdSigma (actualPe N st.free) * listProdSub1 st.free) *
              (listProdPow (remPairs N st) * prodNat remBounds) :=
              Nat.mul_lt_mul_of_pos_left hrem_lt hpos_m
          _ ≤ (listProdSigma st.fixed * listProdPow st.fixed) *
              (listProdPow (actualPe N st.free) * listProdP st.free) *
              (listProdPow (remPairs N st) * prodNat remBounds) :=
              Nat.mul_le_mul_right _ h1
      have hmul_9 : 9 * N * den < 9 * N * den := by
        calc 9 * N * den = (5 * sigma N) * den := by rw [hN.2.2]
          _ = 5 * (sigma N * den) := Nat.mul_assoc 5 (sigma N) den
          _ < 5 * (N * num) := Nat.mul_lt_mul_of_pos_left hsig_lt_num (by decide)
          _ = N * (5 * num) := Nat.mul_left_comm 5 N num
          _ ≤ N * (9 * den) := Nat.mul_le_mul_left N hineq
          _ = 9 * N * den := by rw [Nat.mul_left_comm, ← Nat.mul_assoc]
      omega
  · have hfe_emp : st.free.isEmpty = false := by
      cases h : st.free with | nil => exact absurd h hfe | cons _ _ => rfl
    rw [hfe_emp] at hineq
    simp only [Bool.false_eq_true, false_and, ↓reduceIte, decide_eq_true_eq] at hineq
    have hact_ne : actualPe N st.free ≠ [] := by
      intro h; apply hfe; cases st.free <;> simp_all [actualPe]
    have hfree_strict := hfree_lt.2 hact_ne
    have h1 : (listProdSigma st.fixed * listProdPow st.fixed) *
        (listProdSigma (actualPe N st.free) * listProdSub1 st.free) <
        (listProdSigma st.fixed * listProdPow st.fixed) *
        (listProdPow (actualPe N st.free) * listProdP st.free) :=
      Nat.mul_lt_mul_of_pos_left hfree_strict hfix_pp_pos
    have hsig_lt_num : sigma N * den < N * num := by
      rw [heq_lhs, heq_rhs]
      calc (listProdSigma st.fixed * listProdPow st.fixed) *
            (listProdSigma (actualPe N st.free) * listProdSub1 st.free) *
            (listProdSigma (remPairs N st) * prodSub1Nat remBounds)
          ≤ (listProdSigma st.fixed * listProdPow st.fixed) *
            (listProdSigma (actualPe N st.free) * listProdSub1 st.free) *
            (listProdPow (remPairs N st) * prodNat remBounds) :=
            Nat.mul_le_mul_left _ hrem_le
        _ < (listProdSigma st.fixed * listProdPow st.fixed) *
            (listProdPow (actualPe N st.free) * listProdP st.free) *
            (listProdPow (remPairs N st) * prodNat remBounds) :=
            Nat.mul_lt_mul_of_pos_right h1 hrem_rhs_pos
    have hmul_9 : 9 * N * den < 9 * N * den := by
      calc 9 * N * den = (5 * sigma N) * den := by rw [hN.2.2]
        _ = 5 * (sigma N * den) := Nat.mul_assoc 5 (sigma N) den
        _ < 5 * (N * num) := Nat.mul_lt_mul_of_pos_left hsig_lt_num (by decide)
        _ = N * (5 * num) := Nat.mul_left_comm 5 N num
        _ ≤ N * (9 * den) := Nat.mul_le_mul_left N hineq
        _ = 9 * N * den := by rw [Nat.mul_left_comm, ← Nat.mul_assoc]
    omega

theorem lbPrune_sound {N : Nat} (hN : IsFriendOf10 N) {st : CertState} (hs : StateValid N st)
    (hchk : (let used := st.fixed.length + st.free.length
      if used > st.targetOmega then false
      else
        let rem := st.targetOmega - used
        let num := listProdSigFixed st.fixed * listProdSigFixed st.free
        let den := listProdPowList st.fixed * listProdPowList st.free
        decide (9 * den < 5 * num) || (9 * den == 5 * num && decide (rem > 0))) = true) :
    False := by
  have hp := stateValid_partitions hN hs
  have hused_le := hp.2.2.2.2.1
  have hnot_gt : ¬ (st.fixed.length + st.free.length > st.targetOmega) := by omega
  simp only [hnot_gt, ↓reduceIte, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
    beq_iff_eq] at hchk
  have hpart := prod_partition_eq hN hs
  have hfix_sig_eq : listProdSigFixed st.fixed = listProdSigma st.fixed :=
    listProdSigFixed_eq (fixed_pairs_prime hs)
  have hfree_sig_eq : listProdSigFixed st.free = listProdSigma st.free :=
    listProdSigFixed_eq (free_pairs_prime hs)
  have hfix_pow_eq : listProdPowList st.fixed = listProdPow st.fixed := rfl
  have hfree_pow_eq : listProdPowList st.free = listProdPow st.free := rfl
  have hmono := free_pow_sigma_mono N st.free
    (fun pf hpf => ⟨(hs.freeProps pf hpf).1, (hs.freeProps pf hpf).2.2.2.2⟩)
  have hprops := factorList_props N hN.1
  have hrem_prime : ∀ pe ∈ remPairs N st, IsPrime pe.1 ∧ pe.2 ≥ 1 := fun pe h =>
    ⟨(hprops.2.2.1 pe (List.mem_filter.mp h).1).1, (hprops.2.2.1 pe (List.mem_filter.mp h).1).2.1⟩
  have hrem_lt := listProd_pow_lt_sigma (remPairs N st) hrem_prime
  have hfix_sig_pos : listProdSigma st.fixed ≥ 1 := by
    have hgen : ∀ l : List (Nat × Nat), (∀ pe ∈ l, IsPrime pe.1) → listProdSigma l ≥ 1 := by
      intro l hl
      induction l with
      | nil => decide
      | cons x xs ih =>
        rw [listProdSigma_cons]
        have hx := hl x List.mem_cons_self
        have hsy : sigma (x.1 ^ x.2) > 0 := by
          rw [sigma_prime_pow x.1 x.2 hx]
          have hm : 1 ∈ (List.range (x.2 + 1)).map (fun i => x.1 ^ i) :=
            List.mem_map.mpr ⟨0, List.mem_range.mpr (Nat.zero_lt_succ _), Nat.pow_zero _⟩
          exact Nat.lt_of_lt_of_le (by decide : 0 < 1) (le_sum_of_mem hm)
        exact Nat.mul_pos hsy (ih (fun z hz => hl z (List.mem_cons_of_mem _ hz)))
    exact hgen st.fixed (fixed_pairs_prime hs)
  have hfix_pow_pos : listProdPow st.fixed ≥ 1 := listProdPow_list_pos (fixed_pairs_prime hs)
  have hfree_pow_pos : listProdPow st.free ≥ 1 := listProdPow_list_pos (free_pairs_prime hs)
  have hact_pow_pos : listProdPow (actualPe N st.free) ≥ 1 := by
    refine listProdPow_list_pos ?_
    intro pe hpe; rcases List.mem_map.mp hpe with ⟨pf, hpf, rfl⟩; exact (hs.freeProps pf hpf).1
  have hact_sig_pos : listProdSigma (actualPe N st.free) ≥ 1 := listProdSigma_actualPe_pos hs
  have hrem_pow_pos : listProdPow (remPairs N st) ≥ 1 :=
    listProdPow_list_pos (fun pe h => (hrem_prime pe h).1)
  have hrem_sig_pos : listProdSigma (remPairs N st) ≥ 1 := listProdSigma_rem_pos hN
  let num := listProdSigFixed st.fixed * listProdSigFixed st.free
  let den := listProdPowList st.fixed * listProdPowList st.free
  have hnum_eq : num = listProdSigma st.fixed * listProdSigma st.free := by
    dsimp [num]; rw [hfix_sig_eq, hfree_sig_eq]
  have hden_eq : den = listProdPow st.fixed * listProdPow st.free := by
    dsimp [den]; rw [hfix_pow_eq, hfree_pow_eq]
  have heq_lhs : N * num =
      (listProdSigma st.fixed * listProdPow st.fixed) *
      (listProdSigma st.free * listProdPow (actualPe N st.free)) *
      listProdPow (remPairs N st) := by
    rw [hnum_eq]
    conv => lhs; lhs; rw [← hpart.1]
    simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
  have heq_rhs : sigma N * den =
      (listProdSigma st.fixed * listProdPow st.fixed) *
      (listProdSigma (actualPe N st.free) * listProdPow st.free) *
      listProdSigma (remPairs N st) := by
    rw [hden_eq]
    conv => lhs; lhs; rw [← hpart.2]
    simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
  have hfix_pp_pos : listProdSigma st.fixed * listProdPow st.fixed ≥ 1 :=
    Nat.mul_pos hfix_sig_pos hfix_pow_pos
  have hmid_pos : (listProdSigma st.fixed * listProdPow st.fixed) *
      (listProdSigma (actualPe N st.free) * listProdPow st.free) ≥ 1 :=
    Nat.mul_pos hfix_pp_pos (Nat.mul_pos hact_sig_pos hfree_pow_pos)
  rcases hchk with hlt_strict | ⟨heq_rat, hrem_pos⟩
  · have hle_prod : N * num ≤ sigma N * den := by
      rw [heq_lhs, heq_rhs]
      have h1 : (listProdSigma st.fixed * listProdPow st.fixed) *
            (listProdSigma st.free * listProdPow (actualPe N st.free)) ≤
          (listProdSigma st.fixed * listProdPow st.fixed) *
            (listProdSigma (actualPe N st.free) * listProdPow st.free) :=
        Nat.mul_le_mul_left _ hmono
      exact Nat.mul_le_mul h1 hrem_lt.1
    have hmul_9 : 9 * N * den < 9 * N * den := by
      calc 9 * N * den = N * (9 * den) := by rw [Nat.mul_assoc, Nat.mul_left_comm]
        _ < N * (5 * num) := Nat.mul_lt_mul_of_pos_left hlt_strict hN.1
        _ = 5 * (N * num) := Nat.mul_left_comm N 5 num
        _ ≤ 5 * (sigma N * den) := Nat.mul_le_mul_left 5 hle_prod
        _ = (5 * sigma N) * den := (Nat.mul_assoc 5 (sigma N) den).symm
        _ = 9 * N * den := by rw [hN.2.2]
    omega
  · have hrem_ne : remPairs N st ≠ [] := by
      intro heq
      have := hp.2.2.1
      have hact_len : (actualPe N st.free).length = st.free.length := List.length_map _
      rw [List.length_append, List.length_append, hact_len, heq, List.length_nil] at this
      have := hs.omegaEq
      omega
    have hlt_prod : N * num < sigma N * den := by
      rw [heq_lhs, heq_rhs]
      have h1 : (listProdSigma st.fixed * listProdPow st.fixed) *
            (listProdSigma st.free * listProdPow (actualPe N st.free)) ≤
          (listProdSigma st.fixed * listProdPow st.fixed) *
            (listProdSigma (actualPe N st.free) * listProdPow st.free) :=
        Nat.mul_le_mul_left _ hmono
      calc (listProdSigma st.fixed * listProdPow st.fixed) *
            (listProdSigma st.free * listProdPow (actualPe N st.free)) *
            listProdPow (remPairs N st)
          ≤ (listProdSigma st.fixed * listProdPow st.fixed) *
            (listProdSigma (actualPe N st.free) * listProdPow st.free) *
            listProdPow (remPairs N st) := Nat.mul_le_mul_right _ h1
        _ < (listProdSigma st.fixed * listProdPow st.fixed) *
            (listProdSigma (actualPe N st.free) * listProdPow st.free) *
            listProdSigma (remPairs N st) :=
            Nat.mul_lt_mul_of_pos_left (hrem_lt.2 hrem_ne) hmid_pos
    have hmul_9 : 9 * N * den < 9 * N * den := by
      calc 9 * N * den = N * (9 * den) := by rw [Nat.mul_assoc, Nat.mul_left_comm]
        _ = N * (5 * num) := by rw [heq_rat]
        _ = 5 * (N * num) := Nat.mul_left_comm N 5 num
        _ < 5 * (sigma N * den) := Nat.mul_lt_mul_of_pos_left hlt_prod (by decide)
        _ = (5 * sigma N) * den := (Nat.mul_assoc 5 (sigma N) den).symm
        _ = 9 * N * den := by rw [hN.2.2]
    omega

theorem v3Overflow_sound {N : Nat} (hN : IsFriendOf10 N) {st : CertState} (hs : StateValid N st)
    (hchk : decide (st.v3Fixed > 2) = true) : False := by
  have hv3_gt : st.v3Fixed > 2 := by simp at hchk; exact hchk
  have hpart := prod_partition_eq hN hs
  have hsig_pos_f : listProdSigma st.fixed ≥ 1 := by
    have hgen : ∀ l : List (Nat × Nat), (∀ pe ∈ l, IsPrime pe.1) → listProdSigma l ≥ 1 := by
      intro l hl
      induction l with
      | nil => decide
      | cons x xs ih =>
        rw [listProdSigma_cons]
        have hx := hl x List.mem_cons_self
        have hsy : sigma (x.1 ^ x.2) > 0 := by
          rw [sigma_prime_pow x.1 x.2 hx]
          have hm : 1 ∈ (List.range (x.2 + 1)).map (fun i => x.1 ^ i) :=
            List.mem_map.mpr ⟨0, List.mem_range.mpr (Nat.zero_lt_succ _), Nat.pow_zero _⟩
          exact Nat.lt_of_lt_of_le (by decide : 0 < 1) (le_sum_of_mem hm)
        exact Nat.mul_pos hsy (ih (fun z hz => hl z (List.mem_cons_of_mem _ hz)))
    exact hgen st.fixed (fixed_pairs_prime hs)
  have hsig_pos_rest : listProdSigma (actualPe N st.free) * listProdSigma (remPairs N st) ≥ 1 :=
    Nat.mul_pos (listProdSigma_actualPe_pos hs) (listProdSigma_rem_pos hN)
  have hvp3_part : vp 3 (sigma N) = vp 3 (listProdSigma st.fixed) +
      vp 3 (listProdSigma (actualPe N st.free) * listProdSigma (remPairs N st)) := by
    rw [← hpart.2, Nat.mul_assoc]
    exact vp_mul prime_three hsig_pos_f hsig_pos_rest
  have hvp3_fix : vp 3 (listProdSigma st.fixed) =
      (st.fixed.map (fun pe => vp 3 (sigma (pe.1 ^ pe.2)))).sum :=
    vp_sigma_of_prime_lists prime_three st.fixed (fixed_pairs_prime hs)
  have hle1 : st.v3Fixed ≤ vp 3 (listProdSigma st.fixed) := by
    rw [hs.v3Eq, hvp3_fix]
    exact vp_fixed_le_sum 3 st.fixed
  have hv3 := vp_sigma_friend_3 hN
  omega

theorem v3Missing_sound {N : Nat} (hN : IsFriendOf10 N) {st : CertState} (hs : StateValid N st)
    (hchk : (let used := st.fixed.length + st.free.length
      used == st.targetOmega && st.v3Fixed < 2 && st.free.all (fun pf => pf.1 % 3 != 1)) = true) :
    False := by
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hchk
  rcases hchk with ⟨⟨hused, hv3_lt⟩, hall⟩
  have hp := stateValid_partitions hN hs
  have hrem_nil := (hp.2.2.2.2.2 hused).1
  have hpart := prod_partition_eq hN hs
  rw [hrem_nil] at hpart
  have hrem1 : listProdSigma [] = 1 := by decide
  rw [hrem1, Nat.mul_one] at hpart
  have hsig_pos_f : listProdSigma st.fixed ≥ 1 := by
    have hgen : ∀ l : List (Nat × Nat), (∀ pe ∈ l, IsPrime pe.1) → listProdSigma l ≥ 1 := by
      intro l hl
      induction l with
      | nil => decide
      | cons x xs ih =>
        rw [listProdSigma_cons]
        have hx := hl x List.mem_cons_self
        have hsy : sigma (x.1 ^ x.2) > 0 := by
          rw [sigma_prime_pow x.1 x.2 hx]
          have hm : 1 ∈ (List.range (x.2 + 1)).map (fun i => x.1 ^ i) :=
            List.mem_map.mpr ⟨0, List.mem_range.mpr (Nat.zero_lt_succ _), Nat.pow_zero _⟩
          exact Nat.lt_of_lt_of_le (by decide : 0 < 1) (le_sum_of_mem hm)
        exact Nat.mul_pos hsy (ih (fun z hz => hl z (List.mem_cons_of_mem _ hz)))
    exact hgen st.fixed (fixed_pairs_prime hs)
  have hvp3_sig : vp 3 (sigma N) = vp 3 (listProdSigma st.fixed) + vp 3 (listProdSigma (actualPe N st.free)) := by
    rw [← hpart.2]
    exact vp_mul prime_three hsig_pos_f (listProdSigma_actualPe_pos hs)
  have hvp3_fix : vp 3 (listProdSigma st.fixed) =
      (st.fixed.map (fun pe => vp 3 (sigma (pe.1 ^ pe.2)))).sum :=
    vp_sigma_of_prime_lists prime_three st.fixed (fixed_pairs_prime hs)
  have hvp3_act : vp 3 (listProdSigma (actualPe N st.free)) =
      ((actualPe N st.free).map (fun pe => vp 3 (sigma (pe.1 ^ pe.2)))).sum :=
    vp_sigma_of_prime_lists prime_three (actualPe N st.free)
      (fun pe h => by rcases List.mem_map.mp h with ⟨pf, hpf, rfl⟩; exact (hs.freeProps pf hpf).1)
  have hfix_eq : (st.fixed.map (fun pe => vp 3 (sigma (pe.1 ^ pe.2)))).sum = st.v3Fixed := by
    rw [hs.v3Eq]
    clear hvp3_sig hvp3_fix hvp3_act hpart hrem_nil hp hused hall
    have h5_zero : ∀ pe ∈ st.fixed, pe.1 = 5 → vp 3 (sigma (pe.1 ^ pe.2)) = 0 := by
      intro pe hpe h5
      have hp := hs.fixedProps pe hpe
      have hm : sigma (5 ^ pe.2) % 3 = 1 := by
        have hfl := (factorList_props N hN.1).2.2.2.2 5 prime_five (by rw [← h5]; exact hp.2.1)
        have heven := (friend_factor_even hN hfl).1
        have he2 : pe.2 = 2 * (pe.2 / 2) := by
          have := hp.2.2.1; rw [h5] at this; omega
        rw [he2]
        exact mod3_sigma_of_mod3_eq2 prime_five (by decide)
      rw [h5]
      have hsy : sigma (5 ^ pe.2) > 0 := by
        rw [sigma_prime_pow 5 pe.2 prime_five]
        have h1 : 1 ∈ (List.range (pe.2 + 1)).map (fun i => 5 ^ i) :=
          List.mem_map.mpr ⟨0, List.mem_range.mpr (Nat.zero_lt_succ _), Nat.pow_zero _⟩
        exact Nat.lt_of_lt_of_le (by decide : 0 < 1) (le_sum_of_mem h1)
      have hnd : ¬ (3 ∣ sigma (5 ^ pe.2)) := by intro hd; rcases hd with ⟨t, ht⟩; omega
      exact (vp_unique prime_three hsy (by simp) (by simp [hnd])).symm
    have hgen : ∀ l : List (Nat × Nat), (∀ pe ∈ l, pe.1 = 5 → vp 3 (sigma (pe.1 ^ pe.2)) = 0) →
        (l.map (fun pe => vp 3 (sigma (pe.1 ^ pe.2)))).sum =
        ((l.filter (fun pe => pe.1 != 5)).map (fun pe => vp 3 (sigma (pe.1 ^ pe.2)))).sum := by
      intro l hl
      induction l with
      | nil => simp
      | cons pe xs ih =>
        simp only [List.map_cons, List.sum_cons, List.filter_cons]
        have hrest := ih (fun z hz => hl z (List.mem_cons_of_mem _ hz))
        by_cases h5 : pe.1 = 5
        · have hb : (pe.1 != 5) = false := by simp [h5]
          have h0 := hl pe List.mem_cons_self h5
          simp [hb, h0, hrest]
        · have hb : (pe.1 != 5) = true := by simp [h5]
          simp [hb, hrest]
    exact hgen st.fixed h5_zero
  have hact_zero : ((actualPe N st.free).map (fun pe => vp 3 (sigma (pe.1 ^ pe.2)))).sum = 0 := by
    have hgen : ∀ l : List (Nat × Nat),
        (∀ pe ∈ l, IsPrime pe.1 ∧ pe.1 ∣ N ∧ pe.2 % 2 = 0 ∧ pe.1 % 3 ≠ 1) →
        (l.map (fun pe => vp 3 (sigma (pe.1 ^ pe.2)))).sum = 0 := by
      intro l hl
      induction l with
      | nil => simp
      | cons pe xs ih =>
        have hpe := hl pe List.mem_cons_self
        have h3ne : pe.1 ≠ 3 := fun h3 => friend_not_div_three hN (h3 ▸ hpe.2.1)
        have hmod3 : pe.1 % 3 = 2 := by
          have hne0 : pe.1 % 3 ≠ 0 := by
            intro h0
            have h3p : 3 ∣ pe.1 := Nat.dvd_of_mod_eq_zero h0
            rcases hpe.1.2 3 h3p with h1 | h3eq
            · have := hpe.1.1; omega
            · exact h3ne h3eq.symm
          have := hpe.2.2.2; omega
        have hm : sigma (pe.1 ^ pe.2) % 3 = 1 := by
          have he2 : pe.2 = 2 * (pe.2 / 2) := by omega
          rw [he2]
          exact mod3_sigma_of_mod3_eq2 hpe.1 hmod3
        have hsy : sigma (pe.1 ^ pe.2) > 0 := by
          rw [sigma_prime_pow pe.1 pe.2 hpe.1]
          have h1 : 1 ∈ (List.range (pe.2 + 1)).map (fun i => pe.1 ^ i) :=
            List.mem_map.mpr ⟨0, List.mem_range.mpr (Nat.zero_lt_succ _), Nat.pow_zero _⟩
          exact Nat.lt_of_lt_of_le (by decide : 0 < 1) (le_sum_of_mem h1)
        have hnd : ¬ (3 ∣ sigma (pe.1 ^ pe.2)) := by intro hd; rcases hd with ⟨t, ht⟩; omega
        have hv0 : vp 3 (sigma (pe.1 ^ pe.2)) = 0 :=
          (vp_unique prime_three hsy (by simp) (by simp [hnd])).symm
        simp only [List.map_cons, List.sum_cons, hv0, Nat.zero_add]
        exact ih (fun z hz => hl z (List.mem_cons_of_mem _ hz))
    apply hgen
    intro pe hpe
    rcases List.mem_map.mp hpe with ⟨pf, hpf, rfl⟩
    have hq := hs.freeProps pf hpf
    have hfl := (factorList_props N hN.1).2.2.2.2 pf.1 hq.1 hq.2.1
    have heven := (friend_factor_even hN hfl).1
    have hne1 := List.all_eq_true.mp hall pf hpf
    simp only [bne_iff_ne, ne_eq] at hne1
    exact ⟨hq.1, hq.2.1, heven, hne1⟩
  have hv3 := vp_sigma_friend_3 hN
  omega

theorem v5Overflow_sound {N : Nat} (hN : IsFriendOf10 N) {st : CertState} (hs : StateValid N st)
    (hchk : decide (st.v5Fixed > st.e5 - 1) = true) : False := by
  have hv5_gt : st.v5Fixed > st.e5 - 1 := by simp at hchk; exact hchk
  have hpart := prod_partition_eq hN hs
  have hsig_pos_f : listProdSigma st.fixed ≥ 1 := by
    have hgen : ∀ l : List (Nat × Nat), (∀ pe ∈ l, IsPrime pe.1) → listProdSigma l ≥ 1 := by
      intro l hl
      induction l with
      | nil => decide
      | cons x xs ih =>
        rw [listProdSigma_cons]
        have hx := hl x List.mem_cons_self
        have hsy : sigma (x.1 ^ x.2) > 0 := by
          rw [sigma_prime_pow x.1 x.2 hx]
          have hm : 1 ∈ (List.range (x.2 + 1)).map (fun i => x.1 ^ i) :=
            List.mem_map.mpr ⟨0, List.mem_range.mpr (Nat.zero_lt_succ _), Nat.pow_zero _⟩
          exact Nat.lt_of_lt_of_le (by decide : 0 < 1) (le_sum_of_mem hm)
        exact Nat.mul_pos hsy (ih (fun z hz => hl z (List.mem_cons_of_mem _ hz)))
    exact hgen st.fixed (fixed_pairs_prime hs)
  have hsig_pos_rest : listProdSigma (actualPe N st.free) * listProdSigma (remPairs N st) ≥ 1 :=
    Nat.mul_pos (listProdSigma_actualPe_pos hs) (listProdSigma_rem_pos hN)
  have hvp5_part : vp 5 (sigma N) = vp 5 (listProdSigma st.fixed) +
      vp 5 (listProdSigma (actualPe N st.free) * listProdSigma (remPairs N st)) := by
    rw [← hpart.2, Nat.mul_assoc]
    exact vp_mul prime_five hsig_pos_f hsig_pos_rest
  have hvp5_fix : vp 5 (listProdSigma st.fixed) =
      (st.fixed.map (fun pe => vp 5 (sigma (pe.1 ^ pe.2)))).sum :=
    vp_sigma_of_prime_lists prime_five st.fixed (fixed_pairs_prime hs)
  have hle1 : st.v5Fixed ≤ vp 5 (listProdSigma st.fixed) := by
    rw [hs.v5Eq, hvp5_fix]
    exact vp_fixed_le_sum 5 st.fixed
  have hv5 := vp_sigma_friend_5 hN
  rw [← hs.e5Eq] at hv5
  omega

theorem free_vp5_sum_eq_zero {N : Nat} (hN : IsFriendOf10 N) {st : CertState} (hs : StateValid N st)
    (hall : st.free.all (fun pf => pf.1 % 5 != 1 || pf.1 ∈ st.forbidV5) = true) :
    ((actualPe N st.free).map (fun pe => vp 5 (sigma (pe.1 ^ pe.2)))).sum = 0 := by
  have hgen : ∀ l : List (Nat × Nat),
      (∀ pe ∈ l, IsPrime pe.1 ∧ pe.1 ≠ 5 ∧ pe.2 % 2 = 0 ∧ (pe.1 % 5 ≠ 1 ∨ pe.1 ∈ st.forbidV5) ∧
        pe.2 = vp pe.1 N) →
      (l.map (fun pe => vp 5 (sigma (pe.1 ^ pe.2)))).sum = 0 := by
    intro l hl
    induction l with
    | nil => simp
    | cons pe xs ih =>
      have hpe := hl pe List.mem_cons_self
      have hne0 : pe.1 % 5 ≠ 0 := by
        intro h0
        have h5p : 5 ∣ pe.1 := Nat.dvd_of_mod_eq_zero h0
        rcases hpe.1.2 5 h5p with h1 | h5eq
        · have := hpe.1.1; omega
        · exact hpe.2.1 h5eq.symm
      have he2 : pe.2 = 2 * (pe.2 / 2) := by omega
      have hnd : ¬ (5 ∣ sigma (pe.1 ^ pe.2)) := by
        rcases hpe.2.2.2.1 with hne1 | hforb
        · rw [he2]; exact not_dvd_sigma_of_mod5_ne1 hpe.1 hne0 hne1
        · rw [hpe.2.2.2.2]; exact hs.forbidV5Valid pe.1 hforb
      have hsy : sigma (pe.1 ^ pe.2) > 0 := by
        rw [sigma_prime_pow pe.1 pe.2 hpe.1]
        have h1 : 1 ∈ (List.range (pe.2 + 1)).map (fun i => pe.1 ^ i) :=
          List.mem_map.mpr ⟨0, List.mem_range.mpr (Nat.zero_lt_succ _), Nat.pow_zero _⟩
        exact Nat.lt_of_lt_of_le (by decide : 0 < 1) (le_sum_of_mem h1)
      have hv0 : vp 5 (sigma (pe.1 ^ pe.2)) = 0 :=
        (vp_unique prime_five hsy (by simp) (by simp [hnd])).symm
      simp only [List.map_cons, List.sum_cons, hv0, Nat.zero_add]
      exact ih (fun z hz => hl z (List.mem_cons_of_mem _ hz))
  apply hgen
  intro pe hpe
  rcases List.mem_map.mp hpe with ⟨pf, hpf, rfl⟩
  have hq := hs.freeProps pf hpf
  have hfl := (factorList_props N hN.1).2.2.2.2 pf.1 hq.1 hq.2.1
  have heven := (friend_factor_even hN hfl).1
  have hne5 : pf.1 ≠ 5 := by
    intro h5
    have h5f : 5 ∈ st.fixed.map Prod.fst := List.mem_map.mpr ⟨(5, st.e5), hs.fiveFixed, rfl⟩
    have h5fr : 5 ∈ st.free.map Prod.fst := List.mem_map.mpr ⟨pf, hpf, h5⟩
    exact (List.nodup_append.mp hs.keysNodup).2.2 5 h5f 5 h5fr rfl
  have hcond := List.all_eq_true.mp hall pf hpf
  simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq] at hcond
  exact ⟨hq.1, hne5, heven, hcond, rfl⟩

theorem v5Missing_sound {N : Nat} (hN : IsFriendOf10 N) {st : CertState} (hs : StateValid N st)
    (hchk : (let used := st.fixed.length + st.free.length
      used == st.targetOmega && st.v5Fixed < st.e5 - 1 &&
        st.free.all (fun pf => pf.1 % 5 != 1 || pf.1 ∈ st.forbidV5)) = true) :
    False := by
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hchk
  rcases hchk with ⟨⟨hused, hv5_lt⟩, hall⟩
  have hp := stateValid_partitions hN hs
  have hrem_nil := (hp.2.2.2.2.2 hused).1
  have hpart := prod_partition_eq hN hs
  rw [hrem_nil] at hpart
  have hrem1 : listProdSigma [] = 1 := by decide
  rw [hrem1, Nat.mul_one] at hpart
  have hsig_pos_f : listProdSigma st.fixed ≥ 1 := by
    have hgen : ∀ l : List (Nat × Nat), (∀ pe ∈ l, IsPrime pe.1) → listProdSigma l ≥ 1 := by
      intro l hl
      induction l with
      | nil => decide
      | cons x xs ih =>
        rw [listProdSigma_cons]
        have hx := hl x List.mem_cons_self
        have hsy : sigma (x.1 ^ x.2) > 0 := by
          rw [sigma_prime_pow x.1 x.2 hx]
          have hm : 1 ∈ (List.range (x.2 + 1)).map (fun i => x.1 ^ i) :=
            List.mem_map.mpr ⟨0, List.mem_range.mpr (Nat.zero_lt_succ _), Nat.pow_zero _⟩
          exact Nat.lt_of_lt_of_le (by decide : 0 < 1) (le_sum_of_mem hm)
        exact Nat.mul_pos hsy (ih (fun z hz => hl z (List.mem_cons_of_mem _ hz)))
    exact hgen st.fixed (fixed_pairs_prime hs)
  have hvp5_sig : vp 5 (sigma N) = vp 5 (listProdSigma st.fixed) + vp 5 (listProdSigma (actualPe N st.free)) := by
    rw [← hpart.2]
    exact vp_mul prime_five hsig_pos_f (listProdSigma_actualPe_pos hs)
  have hvp5_fix : vp 5 (listProdSigma st.fixed) =
      (st.fixed.map (fun pe => vp 5 (sigma (pe.1 ^ pe.2)))).sum :=
    vp_sigma_of_prime_lists prime_five st.fixed (fixed_pairs_prime hs)
  have hvp5_act : vp 5 (listProdSigma (actualPe N st.free)) =
      ((actualPe N st.free).map (fun pe => vp 5 (sigma (pe.1 ^ pe.2)))).sum :=
    vp_sigma_of_prime_lists prime_five (actualPe N st.free)
      (fun pe h => by rcases List.mem_map.mp h with ⟨pf, hpf, rfl⟩; exact (hs.freeProps pf hpf).1)
  have hfix_eq : (st.fixed.map (fun pe => vp 5 (sigma (pe.1 ^ pe.2)))).sum = st.v5Fixed := by
    rw [hs.v5Eq]
    clear hvp5_sig hvp5_fix hvp5_act hpart hrem_nil hp hused hall
    have h5_zero : ∀ pe ∈ st.fixed, pe.1 = 5 → vp 5 (sigma (pe.1 ^ pe.2)) = 0 := by
      intro pe _ h5
      rw [h5]
      have hmul := sigma_prime_pow_mul_sub 5 pe.2 prime_five
      have hsy : sigma (5 ^ pe.2) > 0 := by
        rw [sigma_prime_pow 5 pe.2 prime_five]
        have h1 : 1 ∈ (List.range (pe.2 + 1)).map (fun i => 5 ^ i) :=
          List.mem_map.mpr ⟨0, List.mem_range.mpr (Nat.zero_lt_succ _), Nat.pow_zero _⟩
        exact Nat.lt_of_lt_of_le (by decide : 0 < 1) (le_sum_of_mem h1)
      have hnd : ¬ (5 ∣ sigma (5 ^ pe.2)) := by
        intro hd
        have h5p : 5 ∣ 5 ^ (pe.2 + 1) := dvd_self_pow_pos (by omega)
        rcases hd with ⟨t, ht⟩; rcases h5p with ⟨u, hu⟩; omega
      exact (vp_unique prime_five hsy (by simp) (by simp [hnd])).symm
    have hgen : ∀ l : List (Nat × Nat), (∀ pe ∈ l, pe.1 = 5 → vp 5 (sigma (pe.1 ^ pe.2)) = 0) →
        (l.map (fun pe => vp 5 (sigma (pe.1 ^ pe.2)))).sum =
        ((l.filter (fun pe => pe.1 != 5)).map (fun pe => vp 5 (sigma (pe.1 ^ pe.2)))).sum := by
      intro l hl
      induction l with
      | nil => simp
      | cons pe xs ih =>
        simp only [List.map_cons, List.sum_cons, List.filter_cons]
        have hrest := ih (fun z hz => hl z (List.mem_cons_of_mem _ hz))
        by_cases h5 : pe.1 = 5
        · have hb : (pe.1 != 5) = false := by simp [h5]
          have h0 := hl pe List.mem_cons_self h5
          simp [hb, h0, hrest]
        · have hb : (pe.1 != 5) = true := by simp [h5]
          simp [hb, hrest]
    exact hgen st.fixed h5_zero
  have hact_zero := free_vp5_sum_eq_zero hN hs hall
  have hv5 := vp_sigma_friend_5 hN
  rw [← hs.e5Eq] at hv5
  omega

theorem mod4Prune_sound {N : Nat} (hN : IsFriendOf10 N) {st : CertState} (hs : StateValid N st)
    (hchk : (let used := st.fixed.length + st.free.length
      used == st.targetOmega && st.mod8Fixed % 4 != 1 && st.free.all (fun pf => pf.1 % 4 != 1)) = true) :
    False := by
  simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hchk
  rcases hchk with ⟨⟨hused, hmod4_ne⟩, hall⟩
  have hp := stateValid_partitions hN hs
  have hrem_nil := (hp.2.2.2.2.2 hused).1
  have hpart := prod_partition_eq hN hs
  rw [hrem_nil] at hpart
  have hrem1 : listProdSigma [] = 1 := by decide
  rw [hrem1, Nat.mul_one] at hpart
  have hact_mod4 : listProdSigma (actualPe N st.free) % 4 = 1 := by
    have hgen : ∀ l : List (Nat × Nat),
        (∀ pe ∈ l, IsPrime pe.1 ∧ pe.1 % 2 = 1 ∧ pe.2 % 2 = 0 ∧ pe.1 % 4 ≠ 1) →
        listProdSigma l % 4 = 1 := by
      intro l hl
      induction l with
      | nil => decide
      | cons pe xs ih =>
        rw [listProdSigma_cons, Nat.mul_mod]
        have hpe := hl pe List.mem_cons_self
        have he2 : pe.2 = 2 * (pe.2 / 2) := by omega
        have hm4 : sigma (pe.1 ^ pe.2) % 4 = 1 := by
          rw [he2, sigma_prime_pow_even_mod_4 hpe.1 hpe.2.1]
          simp [hpe.2.2.2]
        rw [hm4, ih (fun z hz => hl z (List.mem_cons_of_mem _ hz))]
    apply hgen
    intro pe hpe
    rcases List.mem_map.mp hpe with ⟨pf, hpf, rfl⟩
    have hq := hs.freeProps pf hpf
    have hodd : pf.1 % 2 = 1 := by
      have := friend_least_prime_five hN hq.1 hq.2.1
      rcases Nat.mod_two_eq_zero_or_one pf.1 with he | ho
      · have hd2 : 2 ∣ pf.1 := Nat.dvd_of_mod_eq_zero he
        rcases hq.1.2 2 hd2 with h1 | h2 <;> omega
      · exact ho
    have hfl := (factorList_props N hN.1).2.2.2.2 pf.1 hq.1 hq.2.1
    have heven := (friend_factor_even hN hfl).1
    have hne1 := List.all_eq_true.mp hall pf hpf
    simp only [bne_iff_ne, ne_eq] at hne1
    exact ⟨hq.1, hodd, heven, hne1⟩
  have hsig8 := friend_sigma_mod_8 hN
  have hsig4 : sigma N % 4 = 1 := by omega
  have hfix_mod4 : st.mod8Fixed % 4 = (listProdSigma st.fixed) % 4 := by
    rw [hs.mod8Eq]; omega
  rw [← hpart.2, Nat.mul_mod, hact_mod4, Nat.mul_one, Nat.mod_mod] at hsig4
  omega

theorem mod8Prune_sound {N : Nat} (hN : IsFriendOf10 N) {st : CertState} (hs : StateValid N st)
    (hchk : (let used := st.fixed.length + st.free.length
      used == st.targetOmega && st.mod8Fixed != 5 && st.free.all (fun pf => pf.1 % 8 == 7)) = true) :
    False := by
  simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hchk
  rcases hchk with ⟨⟨hused, hmod8_ne⟩, hall⟩
  have hp := stateValid_partitions hN hs
  have hrem_nil := (hp.2.2.2.2.2 hused).1
  have hpart := prod_partition_eq hN hs
  rw [hrem_nil] at hpart
  have hrem1 : listProdSigma [] = 1 := by decide
  rw [hrem1, Nat.mul_one] at hpart
  have hact_mod8 : listProdSigma (actualPe N st.free) % 8 = 1 := by
    have hgen : ∀ l : List (Nat × Nat),
        (∀ pe ∈ l, IsPrime pe.1 ∧ pe.2 % 2 = 0 ∧ pe.1 % 8 = 7) →
        listProdSigma l % 8 = 1 := by
      intro l hl
      induction l with
      | nil => decide
      | cons pe xs ih =>
        rw [listProdSigma_cons, Nat.mul_mod]
        have hpe := hl pe List.mem_cons_self
        have he2 : pe.2 = 2 * (pe.2 / 2) := by omega
        have hm8 : sigma (pe.1 ^ pe.2) % 8 = 1 := by
          rw [he2, sigma_prime_pow_even_mod_8 hpe.1 (by omega)]
          have : (pe.1 + 1) % 8 = 0 := by omega
          have hmul : ((pe.2 / 2) * (pe.1 + 1)) % 8 = 0 := by
            rw [Nat.mul_mod, this, Nat.mul_zero]
          omega
        rw [hm8, ih (fun z hz => hl z (List.mem_cons_of_mem _ hz))]
    apply hgen
    intro pe hpe
    rcases List.mem_map.mp hpe with ⟨pf, hpf, rfl⟩
    have hq := hs.freeProps pf hpf
    have hfl := (factorList_props N hN.1).2.2.2.2 pf.1 hq.1 hq.2.1
    have heven := (friend_factor_even hN hfl).1
    have h7 := List.all_eq_true.mp hall pf hpf
    simp only [beq_iff_eq] at h7
    exact ⟨hq.1, heven, h7⟩
  have hsig8 := friend_sigma_mod_8 hN
  rw [← hpart.2, Nat.mul_mod, hact_mod8, Nat.mul_one, Nat.mod_mod, ← hs.mod8Eq] at hsig8
  exact hmod8_ne hsig8

theorem force_prime_dvd_N {N p e q : Nat} (hN : IsFriendOf10 N) {st : CertState} (hs : StateValid N st)
    (hmem : (p, e) ∈ st.fixed) (hq5 : q ≥ 5) (hpratt : ∃ cert, checkPratt q cert = true)
    (hdvd_sig : sigmaPowFast p e % q = 0) :
    IsPrime q ∧ q ∣ N := by
  rcases hpratt with ⟨cert, hc⟩
  have hq_prime : IsPrime q := isPrime_of_checkPratt hc
  have hfp := hs.fixedProps (p, e) hmem
  have hpe_eq : sigmaPowFast p e = sigma (p ^ vp p N) := by
    rw [sigmaPowFast_eq hfp.1, ← hfp.2.2.1]
  have hq_sig_pe : q ∣ sigma (p ^ vp p N) := by
    rw [← hpe_eq]; exact Nat.dvd_of_mod_eq_zero hdvd_sig
  have hq_sig : q ∣ sigma N := Nat.dvd_trans hq_sig_pe (sigma_prime_pow_dvd_sigma hN.1 hfp.1 hfp.2.1)
  have hq_9N : q ∣ 9 * N := Nat.dvd_trans hq_sig ⟨5, by rw [Nat.mul_comm (sigma N) 5]; exact hN.2.2.symm⟩
  have hcop : Nat.Coprime q 9 := by
    rcases hq_prime.2 _ (Nat.gcd_dvd_left q 9) with h1 | hqeq
    · exact h1
    · exfalso
      have hq9 : q ∣ 9 := by rw [← hqeq]; exact Nat.gcd_dvd_right q 9
      have h93 : 9 = 3 ^ 2 := by decide
      rw [h93] at hq9
      have hq3 := dvd_prime_of_dvd_pow hq_prime prime_three hq9
      omega
  exact ⟨hq_prime, hcop.dvd_of_dvd_mul_left hq_9N⟩

theorem forceOverflow_sound {N : Nat} (hN : IsFriendOf10 N) {st : CertState} (hs : StateValid N st)
    {p e q : Nat} {cert : PrattCert}
    (hchk : (let used := st.fixed.length + st.free.length
      let known := st.fixed.map Prod.fst ++ st.free.map Prod.fst
      used == st.targetOmega && (p, e) ∈ st.fixed && q ≥ 5 && q != 3 && !(q ∈ known) &&
        checkPratt q cert && sigmaPowFast p e % q == 0) = true) :
    False := by
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, bne_iff_ne, Bool.not_eq_true'] at hchk
  rcases hchk with ⟨⟨⟨⟨⟨⟨hused, hmem⟩, hq5⟩, _⟩, hnot_kn⟩, hc⟩, hdvd⟩
  have hqN := force_prime_dvd_N hN hs hmem hq5 ⟨cert, hc⟩ hdvd
  have hp := stateValid_partitions hN hs
  have hkn := (hp.2.2.2.2.2 hused).2 q hqN.1 hqN.2
  have hnot : ¬ (q ∈ knownKeys st) := by simpa [knownKeys] using hnot_kn
  exact hnot hkn

theorem orderRefute_sound {N : Nat} (hN : IsFriendOf10 N) {st : CertState} (hs : StateValid N st)
    {p : Nat} {reasons : List (Nat × OrderReason)}
    (hchk : (let used := st.fixed.length + st.free.length
      let known := st.fixed.map Prod.fst ++ st.free.map Prod.fst
      used == st.targetOmega && st.free.any (fun pf => pf.1 == p) &&
        let s3 := 3 :: known
        s3.all (fun q =>
          reasons.any (fun qr => qr.1 == q && checkOrderReason p st.e5 st.v3Fixed st.v5Fixed st.mod8Fixed known q qr.2))) = true) :
    False := by
  simp only [Bool.and_eq_true, beq_iff_eq] at hchk
  rcases hchk with ⟨⟨hused, hany⟩, hall⟩
  rw [List.any_eq_true] at hany
  rcases hany with ⟨pf, hpf, hp_eq⟩
  simp only [beq_iff_eq] at hp_eq
  subst hp_eq
  have hpf_props := hs.freeProps pf hpf
  have hp_prime : IsPrime pf.1 := hpf_props.1
  have hp_dvd : pf.1 ∣ N := hpf_props.2.1
  let e := vp pf.1 N
  have hfl := (factorList_props N hN.1).2.2.2.2 pf.1 hp_prime hp_dvd
  have he_even : e % 2 = 0 := (friend_factor_even hN hfl).1
  have he_ge2 : e ≥ 2 := by have := hpf_props.2.2.1; have := hpf_props.2.2.2.2; omega
  have hp_ne5 : pf.1 ≠ 5 := by
    intro h5
    have h5f : 5 ∈ st.fixed.map Prod.fst := List.mem_map.mpr ⟨(5, st.e5), hs.fiveFixed, rfl⟩
    have h5fr : 5 ∈ st.free.map Prod.fst := List.mem_map.mpr ⟨pf, hpf, h5⟩
    exact (List.nodup_append.mp hs.keysNodup).2.2 5 h5f 5 h5fr rfl
  have hsig_gt1 : sigma (pf.1 ^ e) ≥ 2 := by
    have hlt := sigma_prime_pow_gt_pow hp_prime (by omega : e ≥ 1)
    have hp2 := hp_prime.1
    have hpow2 : pf.1 ^ e ≥ 2 := by
      have : pf.1 ^ 1 ≤ pf.1 ^ e := Nat.pow_le_pow_right (by omega) (by omega)
      rw [Nat.pow_one] at this
      omega
    omega
  let t := minDiv (sigma (pf.1 ^ e))
  have ht_spec := minDiv_spec hsig_gt1
  have ht_prime : IsPrime t := ht_spec.1
  have ht_sig_pe : t ∣ sigma (pf.1 ^ e) := ht_spec.2.1
  have ht_sig : t ∣ sigma N := Nat.dvd_trans ht_sig_pe (sigma_prime_pow_dvd_sigma hN.1 hp_prime hp_dvd)
  have ht_9N : t ∣ 9 * N := Nat.dvd_trans ht_sig ⟨5, by rw [Nat.mul_comm (sigma N) 5]; exact hN.2.2.symm⟩
  have hp := stateValid_partitions hN hs
  have ht_in_s3 : t ∈ 3 :: knownKeys st := by
    by_cases ht3 : t = 3
    · exact ht3 ▸ List.mem_cons_self
    · have hcop : Nat.Coprime t 9 := by
        rcases ht_prime.2 _ (Nat.gcd_dvd_left t 9) with h1 | hteq
        · exact h1
        · exfalso
          have ht9 : t ∣ 9 := by rw [← hteq]; exact Nat.gcd_dvd_right t 9
          have h93 : 9 = 3 ^ 2 := by decide
          rw [h93] at ht9
          exact ht3 (dvd_prime_of_dvd_pow ht_prime prime_three ht9)
      have htN : t ∣ N := hcop.dvd_of_dvd_mul_left ht_9N
      exact List.mem_cons_of_mem 3 ((hp.2.2.2.2.2 hused).2 t ht_prime htN)
  have hall' := List.all_eq_true.mp hall t ht_in_s3
  rw [List.any_eq_true] at hall'
  rcases hall' with ⟨⟨q, rsn⟩, _, hqr_chk⟩
  simp only [Bool.and_eq_true, beq_iff_eq] at hqr_chk
  rcases hqr_chk with ⟨rfl, hrsn⟩
  have hnot_t_p : ¬ (t ∣ pf.1) := by
    intro htp
    have hteq : t = pf.1 := by
      rcases hp_prime.2 t htp with h1 | hpeq
      · have := ht_prime.1; omega
      · exact hpeq
    have hmodp := sigma_prime_pow_mod_base hp_prime (by omega : e ≥ 1)
    have ht_eq0 : sigma (pf.1 ^ e) % t = 0 := Nat.mod_eq_zero_of_dvd ht_sig_pe
    rw [hteq] at ht_eq0
    omega
  have hp_e1_mod : pf.1 ^ (e + 1) % t = 1 := by
    have hm := sigma_prime_pow_mul_sub pf.1 e hp_prime
    have hdvd_p1 : t ∣ pf.1 ^ (e + 1) - 1 := by
      have : pf.1 ^ (e + 1) - 1 = (pf.1 - 1) * sigma (pf.1 ^ e) := by omega
      rw [this]; exact Nat.dvd_mul_left_of_dvd ht_sig_pe (pf.1 - 1)
    rcases hdvd_p1 with ⟨u, hu⟩
    have h1 : pf.1 ^ (e + 1) ≥ 1 := Nat.pow_pos (by have := hp_prime.1; omega)
    have hsum : pf.1 ^ (e + 1) = t * u + 1 := by omega
    rw [hsum, Nat.add_mod, Nat.mul_mod_right, Nat.zero_add, Nat.mod_mod, Nat.mod_eq_of_lt ht_prime.1]
  cases rsn with
  | self =>
    unfold checkOrderReason at hrsn
    simp only [beq_iff_eq] at hrsn
    exact hnot_t_p (hrsn ▸ Nat.dvd_refl t)
  | v3Exhausted =>
    unfold checkOrderReason at hrsn
    simp only [Bool.and_eq_true, beq_iff_eq] at hrsn
    rcases hrsn with ⟨ht3, hv3_2⟩
    have hv3_pe : vp 3 (sigma (pf.1 ^ e)) ≥ 1 := by
      rw [← ht3]
      have hsy : sigma (pf.1 ^ e) > 0 := by omega
      rcases Nat.eq_zero_or_pos (vp t (sigma (pf.1 ^ e))) with h0 | hpos
      · exfalso
        have hnd := (vp_pow_dvd t (sigma (pf.1 ^ e)) ht_prime.1 hsy).2
        simp [h0] at hnd
        exact hnd ht_sig_pe
      · exact hpos
    have hpart := prod_partition_eq hN hs
    have hsig_pos_f : listProdSigma st.fixed ≥ 1 := by
      have hgen : ∀ l : List (Nat × Nat), (∀ x ∈ l, IsPrime x.1) → listProdSigma l ≥ 1 := by
        intro l hl
        induction l with
        | nil => decide
        | cons x xs ih =>
          rw [listProdSigma_cons]
          have hx := hl x List.mem_cons_self
          have hsy : sigma (x.1 ^ x.2) > 0 := by
            rw [sigma_prime_pow x.1 x.2 hx]
            have hm : 1 ∈ (List.range (x.2 + 1)).map (fun i => x.1 ^ i) :=
              List.mem_map.mpr ⟨0, List.mem_range.mpr (Nat.zero_lt_succ _), Nat.pow_zero _⟩
            exact Nat.lt_of_lt_of_le (by decide : 0 < 1) (le_sum_of_mem hm)
          exact Nat.mul_pos hsy (ih (fun z hz => hl z (List.mem_cons_of_mem _ hz)))
      exact hgen st.fixed (fixed_pairs_prime hs)
    have hvp3_sig : vp 3 (sigma N) = vp 3 (listProdSigma st.fixed) +
        vp 3 (listProdSigma (actualPe N st.free) * listProdSigma (remPairs N st)) := by
      rw [← hpart.2, Nat.mul_assoc]
      exact vp_mul prime_three hsig_pos_f (Nat.mul_pos (listProdSigma_actualPe_pos hs) (listProdSigma_rem_pos hN))
    have hvp3_fix := vp_sigma_of_prime_lists prime_three st.fixed (fixed_pairs_prime hs)
    have hfix_ge : vp 3 (listProdSigma st.fixed) ≥ 2 := by
      rw [hvp3_fix]; have hle := vp_fixed_le_sum 3 st.fixed; rw [← hs.v3Eq] at hle; omega
    have hvp3_act_rem : vp 3 (listProdSigma (actualPe N st.free) * listProdSigma (remPairs N st)) ≥
        vp 3 (listProdSigma (actualPe N st.free)) := by
      rw [vp_mul prime_three (listProdSigma_actualPe_pos hs) (listProdSigma_rem_pos hN)]; omega
    have hact_ge : vp 3 (listProdSigma (actualPe N st.free)) ≥ vp 3 (sigma (pf.1 ^ e)) := by
      rw [vp_sigma_of_prime_lists prime_three (actualPe N st.free)
        (fun x h => by rcases List.mem_map.mp h with ⟨y, hy, rfl⟩; exact (hs.freeProps y hy).1)]
      have hmem : (pf.1, e) ∈ actualPe N st.free := List.mem_map.mpr ⟨pf, hpf, rfl⟩
      exact le_sum_of_mem (List.mem_map.mpr ⟨(pf.1, e), hmem, rfl⟩)
    have hv3 := vp_sigma_friend_3 hN
    omega
  | v5Exhausted =>
    unfold checkOrderReason at hrsn
    simp only [Bool.and_eq_true, beq_iff_eq] at hrsn
    rcases hrsn with ⟨ht5, hv5_eq⟩
    have hv5_pe : vp 5 (sigma (pf.1 ^ e)) ≥ 1 := by
      rw [← ht5]
      have hsy : sigma (pf.1 ^ e) > 0 := by omega
      rcases Nat.eq_zero_or_pos (vp t (sigma (pf.1 ^ e))) with h0 | hpos
      · exfalso
        have hnd := (vp_pow_dvd t (sigma (pf.1 ^ e)) ht_prime.1 hsy).2
        simp [h0] at hnd
        exact hnd ht_sig_pe
      · exact hpos
    have hpart := prod_partition_eq hN hs
    have hsig_pos_f : listProdSigma st.fixed ≥ 1 := by
      have hgen : ∀ l : List (Nat × Nat), (∀ x ∈ l, IsPrime x.1) → listProdSigma l ≥ 1 := by
        intro l hl
        induction l with
        | nil => decide
        | cons x xs ih =>
          rw [listProdSigma_cons]
          have hx := hl x List.mem_cons_self
          have hsy : sigma (x.1 ^ x.2) > 0 := by
            rw [sigma_prime_pow x.1 x.2 hx]
            have hm : 1 ∈ (List.range (x.2 + 1)).map (fun i => x.1 ^ i) :=
              List.mem_map.mpr ⟨0, List.mem_range.mpr (Nat.zero_lt_succ _), Nat.pow_zero _⟩
            exact Nat.lt_of_lt_of_le (by decide : 0 < 1) (le_sum_of_mem hm)
          exact Nat.mul_pos hsy (ih (fun z hz => hl z (List.mem_cons_of_mem _ hz)))
      exact hgen st.fixed (fixed_pairs_prime hs)
    have hvp5_sig : vp 5 (sigma N) = vp 5 (listProdSigma st.fixed) +
        vp 5 (listProdSigma (actualPe N st.free) * listProdSigma (remPairs N st)) := by
      rw [← hpart.2, Nat.mul_assoc]
      exact vp_mul prime_five hsig_pos_f (Nat.mul_pos (listProdSigma_actualPe_pos hs) (listProdSigma_rem_pos hN))
    have hvp5_fix := vp_sigma_of_prime_lists prime_five st.fixed (fixed_pairs_prime hs)
    have hfix_ge : vp 5 (listProdSigma st.fixed) ≥ st.e5 - 1 := by
      rw [hvp5_fix]; have hle := vp_fixed_le_sum 5 st.fixed; rw [← hs.v5Eq] at hle; omega
    have hvp5_act_rem : vp 5 (listProdSigma (actualPe N st.free) * listProdSigma (remPairs N st)) ≥
        vp 5 (listProdSigma (actualPe N st.free)) := by
      rw [vp_mul prime_five (listProdSigma_actualPe_pos hs) (listProdSigma_rem_pos hN)]; omega
    have hact_ge : vp 5 (listProdSigma (actualPe N st.free)) ≥ vp 5 (sigma (pf.1 ^ e)) := by
      rw [vp_sigma_of_prime_lists prime_five (actualPe N st.free)
        (fun x h => by rcases List.mem_map.mp h with ⟨y, hy, rfl⟩; exact (hs.freeProps y hy).1)]
      have hmem : (pf.1, e) ∈ actualPe N st.free := List.mem_map.mpr ⟨pf, hpf, rfl⟩
      exact le_sum_of_mem (List.mem_map.mpr ⟨(pf.1, e), hmem, rfl⟩)
    have hv5 := vp_sigma_friend_5 hN
    rw [← hs.e5Eq] at hv5
    omega
  | evenPeriod period facs =>
    unfold checkOrderReason at hrsn
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hrsn
    rcases hrsn with ⟨⟨⟨⟨_, hper2⟩, hper_even⟩, hpow_per⟩, hfacs⟩
    have hfermat : pf.1 ^ (t - 1) % t = 1 := fermat_little ht_prime hnot_t_p
    have hord_eq : minOrder pf.1 t = period :=
      exactOrder_of_checkPrattFacs ht_prime hnot_t_p (by omega) hpow_per hfacs
    have hord_dvd : minOrder pf.1 t ∣ e + 1 := minOrder_dvd_of_pow_mod_one ht_prime.1 hfermat hp_e1_mod
    rw [hord_eq] at hord_dvd
    have h2_per : 2 ∣ period := Nat.dvd_of_mod_eq_zero hper_even
    have h2_e1 : 2 ∣ e + 1 := Nat.dvd_trans h2_per hord_dvd
    omega
  | oddOrderEscape ord ordFacs escapeP cert =>
    unfold checkOrderReason at hrsn
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, bne_iff_ne, Bool.not_eq_true'] at hrsn
    rcases hrsn with ⟨⟨⟨⟨⟨⟨⟨⟨hord3, hord_odd⟩, hpow_ord⟩, hcond⟩, hesc5⟩, hesc_nep⟩, hesc_nk⟩, hcert⟩, hdvd_esc⟩
    have hord_dvd_e1 : ord ∣ e + 1 := by
      by_cases hmod1 : pf.1 % t = 1
      · simp [hmod1] at hcond
        rw [hcond]
        have hs := sigma_mod_of_mod_eq1 hp_prime hmod1 (e := e)
        have h0 : sigma (pf.1 ^ e) % t = 0 := Nat.mod_eq_zero_of_dvd ht_sig_pe
        exact Nat.dvd_of_mod_eq_zero (by omega)
      · simp [hmod1] at hcond
        have hfermat : pf.1 ^ (t - 1) % t = 1 := fermat_little ht_prime hnot_t_p
        have hord_eq := exactOrder_of_checkPrattFacs ht_prime hnot_t_p (by omega) hpow_ord hcond
        have hord_dvd := minOrder_dvd_of_pow_mod_one ht_prime.1 hfermat hp_e1_mod
        rwa [hord_eq] at hord_dvd
    have hp_ge2 := hp_prime.1
    have hsub_dvd : pf.1 ^ ord - 1 ∣ pf.1 ^ (e + 1) - 1 :=
      pow_sub_one_dvd_of_dvd (x := pf.1) (by omega) hord_dvd_e1
    have hmul_o := sigma_prime_pow_mul_sub pf.1 (ord - 1) hp_prime
    have hord1 : (ord - 1) + 1 = ord := by omega
    rw [hord1] at hmul_o
    have hmul_e := sigma_prime_pow_mul_sub pf.1 e hp_prime
    have hsig_sub_dvd : (pf.1 - 1) * sigma (pf.1 ^ (ord - 1)) ∣ (pf.1 - 1) * sigma (pf.1 ^ e) := by
      have hs1 : pf.1 ^ ord - 1 = (pf.1 - 1) * sigma (pf.1 ^ (ord - 1)) := by omega
      have hs2 : pf.1 ^ (e + 1) - 1 = (pf.1 - 1) * sigma (pf.1 ^ e) := by omega
      rwa [← hs1, ← hs2]
    have hsig_dvd_pe : sigma (pf.1 ^ (ord - 1)) ∣ sigma (pf.1 ^ e) :=
      Nat.dvd_of_mul_dvd_mul_left (by omega) hsig_sub_dvd
    have hesc_prime : IsPrime escapeP := isPrime_of_checkPratt hcert
    have hesc_sig_ord : escapeP ∣ sigma (pf.1 ^ (ord - 1)) := by
      by_cases hmod1 : pf.1 % escapeP = 1
      · have hord_mod0 : ord % escapeP = 0 := by simpa [hmod1] using hdvd_esc
        have hs := sigma_mod_of_mod_eq1 hp_prime hmod1 (e := ord - 1)
        rw [hord1] at hs
        exact Nat.dvd_of_mod_eq_zero (by omega)
      · have hpow_mod1 : pf.1 ^ ord % escapeP = 1 := by
          simp [hmod1] at hdvd_esc
          rwa [powMod_eq] at hdvd_esc
        have h1_lt : 1 ≤ pf.1 ^ ord := Nat.pow_pos (by omega)
        have h1_mod : 1 % escapeP = 1 := Nat.mod_eq_of_lt (by omega)
        have hdvd_p_ord : escapeP ∣ pf.1 ^ ord - 1 :=
          mod_eq_imp_sub_dvd h1_lt (hpow_mod1.trans h1_mod.symm)
        have hprod_eq : pf.1 ^ ord - 1 = (pf.1 - 1) * sigma (pf.1 ^ (ord - 1)) := by omega
        rw [hprod_eq] at hdvd_p_ord
        have hcop_pm1 : Nat.Coprime escapeP (pf.1 - 1) := by
          rcases hesc_prime.2 _ (Nat.gcd_dvd_left escapeP (pf.1 - 1)) with h1 | heq
          · exact h1
          · exfalso
            have hd_pm1 : escapeP ∣ pf.1 - 1 := by rw [← heq]; exact Nat.gcd_dvd_right escapeP (pf.1 - 1)
            rcases hd_pm1 with ⟨t, ht⟩
            have hpf_eq : pf.1 = escapeP * t + 1 := by omega
            have hm1 : pf.1 % escapeP = 1 := by
              rw [hpf_eq, Nat.add_mod, Nat.mul_mod_right, Nat.zero_add, Nat.mod_mod]
              exact h1_mod
            exact hmod1 hm1
        exact hcop_pm1.dvd_of_dvd_mul_left hdvd_p_ord
    have hesc_sig : escapeP ∣ sigma N :=
      Nat.dvd_trans hesc_sig_ord (Nat.dvd_trans hsig_dvd_pe (sigma_prime_pow_dvd_sigma hN.1 hp_prime hp_dvd))
    have hesc_9N : escapeP ∣ 9 * N :=
      Nat.dvd_trans hesc_sig ⟨5, by rw [Nat.mul_comm (sigma N) 5]; exact hN.2.2.symm⟩
    have hcop : Nat.Coprime escapeP 9 := by
      rcases hesc_prime.2 _ (Nat.gcd_dvd_left escapeP 9) with h1 | heeq
      · exact h1
      · exfalso
        have h9 : escapeP ∣ 9 := by rw [← heeq]; exact Nat.gcd_dvd_right escapeP 9
        have h93 : 9 = 3 ^ 2 := by decide
        rw [h93] at h9
        have he3 := dvd_prime_of_dvd_pow hesc_prime prime_three h9
        omega
    have hesc_N : escapeP ∣ N := hcop.dvd_of_dvd_mul_left hesc_9N
    have hin := (hp.2.2.2.2.2 hused).2 escapeP hesc_prime hesc_N
    have hnot : ¬ (escapeP ∈ knownKeys st) := by simpa [knownKeys] using hesc_nk
    exact hnot hin

theorem mem_removeFree_iff {free : List (Nat × Nat)} {p : Nat} :
    ∀ pf, pf ∈ removeFree free p ↔ pf ∈ free ∧ pf.1 ≠ p := by
  intro pf
  unfold removeFree
  simp [List.mem_filter, bne_iff_ne]

theorem nodup_map_fst_removeFree {free : List (Nat × Nat)} {p : Nat}
    (hn : (free.map Prod.fst).Nodup) :
    ((removeFree free p).map Prod.fst).Nodup := by
  unfold removeFree
  induction free with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.nodup_cons] at hn
    simp only [List.filter_cons]
    split
    · simp only [List.map_cons, List.nodup_cons]
      refine ⟨?_, ih hn.2⟩
      intro hmem
      rcases List.mem_map.mp hmem with ⟨y, hy, hyfst⟩
      exact hn.1 (hyfst ▸ List.mem_map.mpr ⟨y, (List.mem_filter.mp hy).1, rfl⟩)
    · exact ih hn.2

theorem map_fst_updateFree {free : List (Nat × Nat)} {p newE : Nat} :
    (updateFree free p newE).map Prod.fst = free.map Prod.fst := by
  unfold updateFree
  induction free with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons]
    congr 1
    split <;> simp_all

theorem listProdSigma_cons_eq_mul_mod8 (p e : Nat) (l : List (Nat × Nat)) (hp : IsPrime p) :
    (listProdSigma l % 8 * (sigmaPowFast p e % 8)) % 8 = listProdSigma ((p, e) :: l) % 8 := by
  rw [listProdSigma_cons, sigmaPowFast_eq hp, Nat.mul_comm (sigma (p ^ e)), ← Nat.mul_mod]

theorem nodup_fst_mem_eq_snd :
    ∀ {l : List (Nat × Nat)} {a b c : Nat},
      (l.map Prod.fst).Nodup → (a, b) ∈ l → (a, c) ∈ l → b = c := by
  intro l a b c hn h1 h2
  induction l with
  | nil => cases h1
  | cons z zs ih =>
    simp only [List.map_cons, List.nodup_cons] at hn
    rcases List.mem_cons.mp h1 with rfl | h1'
    · rcases List.mem_cons.mp h2 with h2eq | h2'
      · exact (congrArg Prod.snd h2eq).symm
      · exact absurd (List.mem_map.mpr ⟨(a, c), h2', rfl⟩) hn.1
    · rcases List.mem_cons.mp h2 with rfl | h2'
      · exact absurd (List.mem_map.mpr ⟨(a, b), h1', rfl⟩) hn.1
      · exact ih hn.2 h1' h2'

theorem splitFree_step_valid {N : Nat} (hN : IsFriendOf10 N) {st : CertState} (hs : StateValid N st)
    {p minE : Nat} (hfind : st.free.find? (fun pf => pf.1 == p) = some (p, minE)) :
    (vp p N = minE → StateValid N { st with
      fixed := (p, minE) :: st.fixed,
      free := removeFree st.free p,
      v3Fixed := st.v3Fixed + (if p == 5 then 0 else vpFast 3 (sigmaPowFast p minE)),
      v5Fixed := st.v5Fixed + (if p == 5 then 0 else vpFast 5 (sigmaPowFast p minE)),
      mod8Fixed := (st.mod8Fixed * (sigmaPowFast p minE % 8)) % 8 }) ∧
    (vp p N ≠ minE → StateValid N { st with free := updateFree st.free p (minE + 2) }) := by
  have hmem_pf : (p, minE) ∈ st.free := List.mem_of_find?_eq_some hfind
  have hpf_props := hs.freeProps (p, minE) hmem_pf
  have hp_prime := hpf_props.1
  have hp_dvd := hpf_props.2.1
  have hfl := (factorList_props N hN.1).2.2.2.2 p hp_prime hp_dvd
  have he_even : vp p N % 2 = 0 := (friend_factor_even hN hfl).1
  have hp_in_free : p ∈ st.free.map Prod.fst := List.mem_map.mpr ⟨(p, minE), hmem_pf, rfl⟩
  have hp_not_fixed : ¬ (p ∈ st.fixed.map Prod.fst) :=
    fun h => (List.nodup_append.mp hs.keysNodup).2.2 p h p hp_in_free rfl
  have hp_ne5 : p ≠ 5 := fun h => hp_not_fixed (h ▸ List.mem_map.mpr ⟨(5, st.e5), hs.fiveFixed, rfl⟩)
  constructor
  · intro heq
    refine
      { omegaEq := hs.omegaEq
        e5Eq := hs.e5Eq
        fiveFixed := List.mem_cons_of_mem _ hs.fiveFixed
        cursorPos := hs.cursorPos
        cursorOdd := hs.cursorOdd
        keysNodup := ?_
        fixedProps := ?_
        freeProps := ?_
        remCursor := ?_
        v3Eq := ?_
        v5Eq := ?_
        mod8Eq := ?_
        forbidV5Valid := hs.forbidV5Valid }
    · simp only [knownKeys, List.map_cons]
      have hdisj := List.nodup_append.mp hs.keysNodup
      have hnod_rem := nodup_map_fst_removeFree (p := p) hdisj.2.1
      have hfix_nodup : (p :: st.fixed.map Prod.fst).Nodup :=
        List.nodup_cons.mpr ⟨hp_not_fixed, hdisj.1⟩
      apply List.nodup_append.mpr
      refine ⟨hfix_nodup, hnod_rem, ?_⟩
      intro x hx1 y hx2 hxy
      subst hxy
      rcases List.mem_map.mp hx2 with ⟨z, hz, rfl⟩
      have hzm := (mem_removeFree_iff z).mp hz
      rcases List.mem_cons.mp hx1 with hxz | hxf
      · exact hzm.2 (hxz ▸ rfl)
      · exact hdisj.2.2 z.1 hxf z.1 (List.mem_map.mpr ⟨z, hzm.1, rfl⟩) rfl
    · intro pe hpe
      rcases List.mem_cons.mp hpe with rfl | hpe_f
      · exact ⟨hp_prime, hp_dvd, heq.symm, hpf_props.2.2.1⟩
      · exact hs.fixedProps pe hpe_f
    · intro pf hpf
      exact hs.freeProps pf ((mem_removeFree_iff pf).mp hpf).1
    · intro r hr hrN hrnk
      apply hs.remCursor r hr hrN
      intro hrk
      simp only [knownKeys, List.mem_append] at hrk hrnk
      rcases hrk with hrf | hrfr
      · exact hrnk (Or.inl (List.mem_cons_of_mem _ hrf))
      · rcases List.mem_map.mp hrfr with ⟨y, hy, rfl⟩
        by_cases hyp : y.1 = p
        · exact hrnk (Or.inl (hyp ▸ List.mem_cons_self))
        · exact hrnk (Or.inr (List.mem_map.mpr ⟨y, (mem_removeFree_iff y).mpr ⟨hy, hyp⟩, rfl⟩))
    · dsimp only
      have hsig_pos : sigmaPowFast p minE > 0 := by
        rw [sigmaPowFast_eq hp_prime, sigma_prime_pow p minE hp_prime]
        have hm : 1 ∈ (List.range (minE + 1)).map (fun i => p ^ i) :=
          List.mem_map.mpr ⟨0, List.mem_range.mpr (Nat.zero_lt_succ _), Nat.pow_zero _⟩
        exact Nat.lt_of_lt_of_le (by decide : 0 < 1) (le_sum_of_mem hm)
      rw [vpFast_eq (by decide) hsig_pos, hs.v3Eq, sigmaPowFast_eq hp_prime]
      have hb1 : (p == 5) = false := by simp [hp_ne5]
      have hb2 : (p != 5) = true := by simp [hp_ne5]
      simp only [List.filter_cons, hb1, hb2, Bool.false_eq_true, ↓reduceIte,
        List.map_cons, List.sum_cons]
      omega
    · dsimp only
      have hsig_pos : sigmaPowFast p minE > 0 := by
        rw [sigmaPowFast_eq hp_prime, sigma_prime_pow p minE hp_prime]
        have hm : 1 ∈ (List.range (minE + 1)).map (fun i => p ^ i) :=
          List.mem_map.mpr ⟨0, List.mem_range.mpr (Nat.zero_lt_succ _), Nat.pow_zero _⟩
        exact Nat.lt_of_lt_of_le (by decide : 0 < 1) (le_sum_of_mem hm)
      rw [vpFast_eq (by decide) hsig_pos, hs.v5Eq, sigmaPowFast_eq hp_prime]
      have hb1 : (p == 5) = false := by simp [hp_ne5]
      have hb2 : (p != 5) = true := by simp [hp_ne5]
      simp only [List.filter_cons, hb1, hb2, Bool.false_eq_true, ↓reduceIte,
        List.map_cons, List.sum_cons]
      omega
    · dsimp only
      rw [hs.mod8Eq]
      exact listProdSigma_cons_eq_mul_mod8 p minE st.fixed hp_prime
  · intro hne
    refine
      { omegaEq := hs.omegaEq
        e5Eq := hs.e5Eq
        fiveFixed := hs.fiveFixed
        cursorPos := hs.cursorPos
        cursorOdd := hs.cursorOdd
        keysNodup := by simp only [knownKeys, map_fst_updateFree]; exact hs.keysNodup
        fixedProps := hs.fixedProps
        freeProps := ?_
        remCursor := by
          intro r hr hrN hrnk
          apply hs.remCursor r hr hrN
          simpa [knownKeys, map_fst_updateFree] using hrnk
        v3Eq := hs.v3Eq
        v5Eq := hs.v5Eq
        mod8Eq := hs.mod8Eq
        forbidV5Valid := hs.forbidV5Valid }
    intro pf hpf
    unfold updateFree at hpf
    rcases List.mem_map.mp hpf with ⟨y, hy, hy_eq⟩
    by_cases hyp : y.1 == p
    · simp only [hyp, ↓reduceIte] at hy_eq
      subst hy_eq
      have hyp' : y.1 = p := by simpa using hyp
      have hy_props := hs.freeProps y hy
      rw [hyp'] at hy_props
      have hnod_free := (List.nodup_append.mp hs.keysNodup).2.1
      have hy_eq_snd : y.2 = minE := by
        have hy_pair : (p, y.2) ∈ st.free := by rw [← hyp']; exact hy
        exact nodup_fst_mem_eq_snd hnod_free hy_pair hmem_pf
      have hy_vp : vp p N ≥ minE + 2 := by omega
      refine ⟨hp_prime, hp_dvd, by omega, by omega, hy_vp⟩
    · simp only [hyp, Bool.false_eq_true, ↓reduceIte] at hy_eq
      subst hy_eq
      exact hs.freeProps y hy

theorem branchPrime_step_valid {N : Nat} (hN : IsFriendOf10 N) {st : CertState} (hs : StateValid N st)
    {cap : Nat} {cands : List (Nat × PrattCert × CertTree)} {wits : List (Nat × Nat)}
    (hcur_odd : st.cursor % 2 = 1) (hcap_ge : cap ≥ st.cursor)
    (_hall_cands : ∀ q ∈ cands.map Prod.fst, st.cursor ≤ q ∧ q < cap ∧ ¬ (q ∈ knownKeys st))
    (hrange : checkRangeComp st.cursor cap (knownKeys st ++ cands.map Prod.fst) wits = true)
    (_hcands_prime : ∀ q cert ch, (q, cert, ch) ∈ cands → IsPrime q) :
    (StateValid N { st with cursor := if cap % 2 == 0 then cap + 1 else cap }) ∨
    (∃ q cert ch, (q, cert, ch) ∈ cands ∧
      StateValid N { st with free := (q, 2) :: st.free, cursor := q + 2 }) := by
  by_cases hex : ∃ r, IsPrime r ∧ r ∣ N ∧ ¬ (r ∈ knownKeys st) ∧ r < cap
  · right
    have hfl_rem : (remPairs N st).filter (fun pe => pe.1 < cap) ≠ [] := by
      rcases hex with ⟨r, hr, hrN, hrnk, hrcap⟩
      have hmem := (factorList_props N hN.1).2.2.2.2 r hr hrN
      have h1 : (r, vp r N) ∈ (remPairs N st).filter (fun pe => pe.1 < cap) := by
        simp only [remPairs, List.mem_filter, decide_eq_true_eq, Bool.not_eq_true']
        refine ⟨⟨hmem, by simp [hrnk]⟩, hrcap⟩
      intro heq; rw [heq] at h1; cases h1
    cases hfilt : (remPairs N st).filter (fun pe => pe.1 < cap) with
    | nil => exact absurd hfilt hfl_rem
    | cons pe0 rest =>
      have hpw_all : ((remPairs N st).filter (fun pe => pe.1 < cap)).Pairwise (·.1 < ·.1) :=
        pairwise_filter (pairwise_filter (factorList_props N hN.1).2.2.2.1)
      rw [hfilt] at hpw_all
      have hpe0_mem : pe0 ∈ (remPairs N st).filter (fun pe => pe.1 < cap) := by
        rw [hfilt]; exact List.mem_cons_self
      have hpe0_fl := (List.mem_filter.mp (List.mem_filter.mp hpe0_mem).1).1
      have hpe0_nk : ¬ (pe0.1 ∈ knownKeys st) := by
        have := (List.mem_filter.mp (List.mem_filter.mp hpe0_mem).1).2
        simpa using this
      have hpe0_lt : pe0.1 < cap := by simpa using (List.mem_filter.mp hpe0_mem).2
      have hpe0_p := (factorList_props N hN.1).2.2.1 pe0 hpe0_fl
      have hpe0_dvd : pe0.1 ∣ N := Nat.dvd_trans (dvd_self_pow_pos hpe0_p.2.1) hpe0_p.2.2.1
      have hpe0_cur : st.cursor ≤ pe0.1 := hs.remCursor pe0.1 hpe0_p.1 hpe0_dvd hpe0_nk
      have hpe0_odd : pe0.1 % 2 = 1 := by
        have := hs.cursorPos
        rcases Nat.mod_two_eq_zero_or_one pe0.1 with he | ho
        · exfalso
          rcases hpe0_p.1.2 2 (Nat.dvd_of_mod_eq_zero he) with h1 | h2 <;> omega
        · exact ho
      have hsound := checkRangeComp_sound hcur_odd hrange pe0.1 hpe0_cur hpe0_lt hpe0_p.1 hpe0_odd
      have hmem_cands : pe0.1 ∈ cands.map Prod.fst := by
        rcases List.mem_append.mp hsound with hk | hc
        · exact absurd hk hpe0_nk
        · exact hc
      rcases List.mem_map.mp hmem_cands with ⟨⟨q, cert, ch⟩, hqc, hqfst⟩
      dsimp only at hqfst
      subst hqfst
      refine ⟨pe0.1, cert, ch, hqc, ?_⟩
      have hfl_q := (factorList_props N hN.1).2.2.2.2 pe0.1 hpe0_p.1 hpe0_dvd
      have heven_q := friend_factor_even hN hfl_q
      have hnod_keys : (knownKeys { st with free := (pe0.1, 2) :: st.free, cursor := pe0.1 + 2 }).Nodup := by
        simp only [knownKeys, List.map_cons]
        have hdisj := List.nodup_append.mp hs.keysNodup
        apply List.nodup_append.mpr
        refine ⟨hdisj.1, List.nodup_cons.mpr ⟨?_, hdisj.2.1⟩, ?_⟩
        · intro hm
          exact hpe0_nk (List.mem_append_right _ hm)
        · intro x hx1 y hx2 hxy
          subst hxy
          rcases List.mem_cons.mp hx2 with rfl | hx2'
          · exact hpe0_nk (List.mem_append_left _ hx1)
          · exact hdisj.2.2 x hx1 x hx2' rfl
      refine
        { omegaEq := hs.omegaEq
          e5Eq := hs.e5Eq
          fiveFixed := hs.fiveFixed
          cursorPos := by dsimp only; have := hs.cursorPos; have := hpe0_cur; omega
          cursorOdd := by dsimp only; omega
          keysNodup := hnod_keys
          fixedProps := hs.fixedProps
          freeProps := ?_
          remCursor := ?_
          v3Eq := hs.v3Eq
          v5Eq := hs.v5Eq
          mod8Eq := hs.mod8Eq
          forbidV5Valid := hs.forbidV5Valid }
      · intro pf hpf
        rcases List.mem_cons.mp hpf with rfl | hpf_old
        · exact ⟨hpe0_p.1, hpe0_dvd, by omega, by change 2 % 2 = 0; decide, heven_q.2⟩
        · exact hs.freeProps pf hpf_old
      · intro r hr hrN hrnk
        have hr_not_old : ¬ (r ∈ knownKeys st) := by
          intro hrk
          simp only [knownKeys, List.mem_append, List.map_cons, List.mem_cons] at hrk hrnk
          rcases hrk with h | h
          · exact hrnk (Or.inl h)
          · exact hrnk (Or.inr (Or.inr h))
        have hr_ne : r ≠ pe0.1 := by
          intro heq
          apply hrnk
          simp only [knownKeys, List.map_cons, List.mem_append, List.mem_cons]
          exact Or.inr (Or.inl heq)
        by_cases hrcap : r < cap
        · have hr_mem : (r, vp r N) ∈ (remPairs N st).filter (fun pe => pe.1 < cap) := by
            simp only [remPairs, List.mem_filter, decide_eq_true_eq, Bool.not_eq_true']
            exact ⟨⟨(factorList_props N hN.1).2.2.2.2 r hr hrN, by simp [hr_not_old]⟩, hrcap⟩
          rw [hfilt] at hr_mem
          rcases List.mem_cons.mp hr_mem with heq | hr_rest
          · exact absurd (congrArg Prod.fst heq) hr_ne
          · have hlt := (List.pairwise_cons.mp hpw_all).1 (r, vp r N) hr_rest
            dsimp only at hlt
            have hr_odd : r % 2 = 1 := by
              have := hs.remCursor r hr hrN hr_not_old
              have := hs.cursorPos
              rcases Nat.mod_two_eq_zero_or_one r with he | ho
              · exfalso
                rcases hr.2 2 (Nat.dvd_of_mod_eq_zero he) with h1 | h2 <;> omega
              · exact ho
            dsimp only
            have := hpe0_odd
            omega
        · have hr_odd : r % 2 = 1 := by
            have := hs.remCursor r hr hrN hr_not_old
            have := hs.cursorPos
            rcases Nat.mod_two_eq_zero_or_one r with he | ho
            · exfalso
              rcases hr.2 2 (Nat.dvd_of_mod_eq_zero he) with h1 | h2 <;> omega
            · exact ho
          dsimp only
          omega
  · left
    refine
      { omegaEq := hs.omegaEq
        e5Eq := hs.e5Eq
        fiveFixed := hs.fiveFixed
        cursorPos := by dsimp only; have := hs.cursorPos; by_cases h2 : (cap % 2 == 0) = true <;> simp [h2] <;> omega
        cursorOdd := by dsimp only; by_cases h2 : (cap % 2 == 0) = true <;> simp_all <;> omega
        keysNodup := hs.keysNodup
        fixedProps := hs.fixedProps
        freeProps := hs.freeProps
        remCursor := ?_
        v3Eq := hs.v3Eq
        v5Eq := hs.v5Eq
        mod8Eq := hs.mod8Eq
        forbidV5Valid := hs.forbidV5Valid }
    intro r hr hrN hrnk
    have hrcap : ¬ (r < cap) := fun hlt => hex ⟨r, hr, hrN, hrnk, hlt⟩
    have hr_cur := hs.remCursor r hr hrN hrnk
    have hr_odd : r % 2 = 1 := by
      have := hs.cursorPos
      rcases Nat.mod_two_eq_zero_or_one r with he | ho
      · exfalso
        rcases hr.2 2 (Nat.dvd_of_mod_eq_zero he) with h1 | h2 <;> omega
      · exact ho
    dsimp only
    by_cases h2 : (cap % 2 == 0) = true
    · have h2' : cap % 2 = 0 := by simpa using h2
      simp only [h2, ↓reduceIte]
      omega
    · simp only [h2, Bool.false_eq_true, ↓reduceIte]
      omega

theorem phi5_prime_dvd_N {N w q : Nat} (hN : IsFriendOf10 N) (hw : IsPrime w) (hwN : w ∣ N)
    (hw5 : w % 5 = 1) (h5sig : 5 ∣ sigma (w ^ vp w N)) (hq : IsPrime q) (hq7 : q ≥ 7)
    (hqphi : q ∣ phi5Val w) :
    q ∣ N := by
  have hk_e1 : 5 ^ 1 ∣ vp w N + 1 := pow5_dvd_exp_of_dvd_sigma hw hw5 1 (vp w N) (by simpa using h5sig)
  have hgeom : (1 + w + w ^ 2 + w ^ 3 + w ^ 4) ∣ sigma (w ^ vp w N) := by
    have h := geom5_dvd_sigma_of_pow5_dvd hw hk_e1 (by decide : (1 : Nat) ≤ 1) (by decide : (1 : Nat) ≤ 1)
    simpa [Nat.pow_zero, Nat.pow_one] using h
  have hq_sig_w : q ∣ sigma (w ^ vp w N) := by
    rw [phi5Val_eq] at hqphi
    exact Nat.dvd_trans hqphi hgeom
  have hq_sig : q ∣ sigma N := Nat.dvd_trans hq_sig_w (sigma_prime_pow_dvd_sigma hN.1 hw hwN)
  have hq_9N : q ∣ 9 * N := Nat.dvd_trans hq_sig ⟨5, by rw [Nat.mul_comm (sigma N) 5]; exact hN.2.2.symm⟩
  have hcop : Nat.Coprime q 9 := by
    rcases hq.2 _ (Nat.gcd_dvd_left q 9) with h1 | hqeq
    · exact h1
    · exfalso
      have hq9 : q ∣ 9 := by rw [← hqeq]; exact Nat.gcd_dvd_right q 9
      have h93 : (9 : Nat) = 3 ^ 2 := by decide
      rw [h93] at hq9
      have hq3 := dvd_prime_of_dvd_pow hq prime_three hq9
      omega
  exact hcop.dvd_of_dvd_mul_left hq_9N

theorem v5SplitOverflow_step {N : Nat} (hN : IsFriendOf10 N) {st : CertState} (hs : StateValid N st)
    {w : Nat} {qs : List (Nat × PrattCert)}
    (hw_free : st.free.any (fun pf => pf.1 == w) = true)
    (hw5 : w % 5 = 1)
    (hpw : pairwiseLtNat (qs.map Prod.fst) = true)
    (hall : qs.all (fun qc => qc.1 ≥ 7 && !(qc.1 ∈ knownKeys st) && checkPratt qc.1 qc.2 && phi5Val w % qc.1 == 0) = true)
    (hlen_gt : st.fixed.length + st.free.length + qs.length > st.targetOmega) :
    StateValid N { st with forbidV5 := w :: st.forbidV5 } := by
  rw [List.any_eq_true] at hw_free
  rcases hw_free with ⟨pf, hpf, hpfw⟩
  simp only [beq_iff_eq] at hpfw
  have hpf_props := hs.freeProps pf hpf
  have hw_p : IsPrime w := hpfw ▸ hpf_props.1
  have hw_N : w ∣ N := hpfw ▸ hpf_props.2.1
  refine
    { omegaEq := hs.omegaEq
      e5Eq := hs.e5Eq
      fiveFixed := hs.fiveFixed
      cursorPos := hs.cursorPos
      cursorOdd := hs.cursorOdd
      keysNodup := hs.keysNodup
      fixedProps := hs.fixedProps
      freeProps := hs.freeProps
      remCursor := hs.remCursor
      v3Eq := hs.v3Eq
      v5Eq := hs.v5Eq
      mod8Eq := hs.mod8Eq
      forbidV5Valid := ?_ }
  intro x hx
  rcases List.mem_cons.mp hx with rfl | hx_old
  · intro h5dvd
    have hprops := factorList_props N hN.1
    have hq_nodup : (qs.map Prod.fst).Nodup :=
      List.Pairwise.imp Nat.ne_of_lt (pairwiseLtNat_iff.mp hpw)
    have hdisj : ∀ a ∈ knownKeys st, ∀ b ∈ qs.map Prod.fst, a ≠ b := by
      intro a ha b hb heq
      subst heq
      rcases List.mem_map.mp hb with ⟨qc, hqc, rfl⟩
      have hchk := List.all_eq_true.mp hall qc hqc
      simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
        decide_eq_false_iff_not, beq_iff_eq] at hchk
      exact hchk.1.1.2 ha
    have hcomb_nodup : (knownKeys st ++ qs.map Prod.fst).Nodup :=
      List.nodup_append.mpr ⟨hs.keysNodup, hq_nodup, hdisj⟩
    have hcomb_sub : ∀ y, y ∈ knownKeys st ++ qs.map Prod.fst → y ∈ (factorList N).map Prod.fst := by
      intro y hy
      rcases List.mem_append.mp hy with hyk | hyq
      · simp only [knownKeys, List.mem_append] at hyk
        rcases hyk with hyf | hyfr
        · rcases List.mem_map.mp hyf with ⟨pe, hpe, rfl⟩
          have hp := hs.fixedProps pe hpe
          exact List.mem_map.mpr ⟨(pe.1, vp pe.1 N), hprops.2.2.2.2 pe.1 hp.1 hp.2.1, rfl⟩
        · rcases List.mem_map.mp hyfr with ⟨pf', hpf', rfl⟩
          have hp := hs.freeProps pf' hpf'
          exact List.mem_map.mpr ⟨(pf'.1, vp pf'.1 N), hprops.2.2.2.2 pf'.1 hp.1 hp.2.1, rfl⟩
      · rcases List.mem_map.mp hyq with ⟨qc, hqc, rfl⟩
        have hchk := List.all_eq_true.mp hall qc hqc
        simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
          decide_eq_false_iff_not, beq_iff_eq] at hchk
        have hq_p : IsPrime qc.1 := isPrime_of_checkPratt hchk.1.2
        have hq_N : qc.1 ∣ N :=
          phi5_prime_dvd_N hN hw_p hw_N hw5 h5dvd hq_p hchk.1.1.1 (Nat.dvd_of_mod_eq_zero hchk.2)
        exact List.mem_map.mpr ⟨(qc.1, vp qc.1 N), hprops.2.2.2.2 qc.1 hq_p hq_N, rfl⟩
    have hlen := length_le_of_nodup_subset hcomb_nodup hcomb_sub
    have hlen_c : (knownKeys st ++ qs.map Prod.fst).length =
        st.fixed.length + st.free.length + qs.length := by
      simp [knownKeys, Nat.add_assoc]
    have hlen_fl : ((factorList N).map Prod.fst).length = (factorList N).length := List.length_map _
    have := hs.omegaEq
    omega
  · exact hs.forbidV5Valid x hx_old

theorem v5SplitForce_step {N : Nat} (hN : IsFriendOf10 N) {st : CertState} (hs : StateValid N st)
    {w minE : Nat} {qs : List (Nat × PrattCert)}
    (hfind : st.free.find? (fun pf => pf.1 == w) = some (w, minE))
    (hw5 : w % 5 = 1)
    (hpw : pairwiseLtNat (qs.map Prod.fst) = true)
    (hall : qs.all (fun qc => qc.1 ≥ 7 && !(qc.1 ∈ knownKeys st) && checkPratt qc.1 qc.2 && phi5Val w % qc.1 == 0) = true) :
    (5 ∣ sigma (w ^ vp w N) →
      StateValid N { st with free := (qs.map Prod.fst).map (fun q => (q, 2)) ++ updateFree st.free w (max minE 4) }) ∧
    (¬ (5 ∣ sigma (w ^ vp w N)) →
      StateValid N { st with forbidV5 := w :: st.forbidV5 }) := by
  have hmem_pf : (w, minE) ∈ st.free := List.mem_of_find?_eq_some hfind
  have hpf_props := hs.freeProps (w, minE) hmem_pf
  have hw_p : IsPrime w := hpf_props.1
  have hw_N : w ∣ N := hpf_props.2.1
  constructor
  · intro h5dvd
    have h5_e1 : 5 ∣ vp w N + 1 := by
      have h := pow5_dvd_exp_of_dvd_sigma hw_p hw5 1 (vp w N) (by simpa using h5dvd)
      simpa using h
    have h5_mod : (vp w N + 1) % 5 = 0 := Nat.mod_eq_zero_of_dvd h5_e1
    have hfl_w := (factorList_props N hN.1).2.2.2.2 w hw_p hw_N
    have heven_w := (friend_factor_even hN hfl_w).1
    have hmin_le : minE ≤ vp w N := hpf_props.2.2.2.2
    have hmin_ge2 : minE ≥ 2 := hpf_props.2.2.1
    have hvp_ge4 : vp w N ≥ 4 := by omega
    have hmax_le : max minE 4 ≤ vp w N := Nat.max_le.mpr ⟨hmin_le, hvp_ge4⟩
    have hq_nodup : (qs.map Prod.fst).Nodup :=
      List.Pairwise.imp Nat.ne_of_lt (pairwiseLtNat_iff.mp hpw)
    have hupd_fst : (updateFree st.free w (max minE 4)).map Prod.fst = st.free.map Prod.fst :=
      map_fst_updateFree
    have hnew_fst : ((qs.map Prod.fst).map (fun q => (q, 2)) ++ updateFree st.free w (max minE 4)).map Prod.fst =
        qs.map Prod.fst ++ st.free.map Prod.fst := by
      simp [List.map_append, List.map_map, Function.comp_def, hupd_fst]
    refine
      { omegaEq := hs.omegaEq
        e5Eq := hs.e5Eq
        fiveFixed := hs.fiveFixed
        cursorPos := hs.cursorPos
        cursorOdd := hs.cursorOdd
        keysNodup := ?_
        fixedProps := hs.fixedProps
        freeProps := ?_
        remCursor := ?_
        v3Eq := hs.v3Eq
        v5Eq := hs.v5Eq
        mod8Eq := hs.mod8Eq
        forbidV5Valid := hs.forbidV5Valid }
    · simp only [knownKeys, hnew_fst]
      have hdisj := List.nodup_append.mp hs.keysNodup
      have hq_not_kn : ∀ x ∈ st.fixed.map Prod.fst, ∀ y ∈ qs.map Prod.fst, x ≠ y := by
        intro x hx y hy heq
        subst heq
        rcases List.mem_map.mp hy with ⟨qc, hqc, rfl⟩
        have hchk := List.all_eq_true.mp hall qc hqc
        simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
          decide_eq_false_iff_not, beq_iff_eq] at hchk
        exact hchk.1.1.2 (List.mem_append_left _ hx)
      have hq_not_fr : ∀ x ∈ qs.map Prod.fst, ∀ y ∈ st.free.map Prod.fst, x ≠ y := by
        intro x hx y hy heq
        subst heq
        rcases List.mem_map.mp hx with ⟨qc, hqc, rfl⟩
        have hchk := List.all_eq_true.mp hall qc hqc
        simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
          decide_eq_false_iff_not, beq_iff_eq] at hchk
        exact hchk.1.1.2 (List.mem_append_right _ hy)
      have hfr_nodup : (qs.map Prod.fst ++ st.free.map Prod.fst).Nodup :=
        List.nodup_append.mpr ⟨hq_nodup, hdisj.2.1, hq_not_fr⟩
      apply List.nodup_append.mpr
      refine ⟨hdisj.1, hfr_nodup, ?_⟩
      intro x hx y hy heq
      rcases List.mem_append.mp hy with hyq | hyf
      · exact hq_not_kn x hx y hyq heq
      · exact hdisj.2.2 x hx y hyf heq
    · intro pf hpf
      rcases List.mem_append.mp hpf with hpf_q | hpf_upd
      · rcases List.mem_map.mp hpf_q with ⟨q, hq_mem, rfl⟩
        rcases List.mem_map.mp hq_mem with ⟨qc, hqc, rfl⟩
        have hchk := List.all_eq_true.mp hall qc hqc
        simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
          decide_eq_false_iff_not, beq_iff_eq] at hchk
        have hqp : IsPrime qc.1 := isPrime_of_checkPratt hchk.1.2
        have hqN : qc.1 ∣ N :=
          phi5_prime_dvd_N hN hw_p hw_N hw5 h5dvd hqp hchk.1.1.1 (Nat.dvd_of_mod_eq_zero hchk.2)
        have hfl_q := (factorList_props N hN.1).2.2.2.2 qc.1 hqp hqN
        have heven_q := friend_factor_even hN hfl_q
        exact ⟨hqp, hqN, by omega, by change 2 % 2 = 0; decide, heven_q.2⟩
      · unfold updateFree at hpf_upd
        rcases List.mem_map.mp hpf_upd with ⟨y, hy, hy_eq⟩
        by_cases hyw : y.1 == w
        · simp only [hyw, ↓reduceIte] at hy_eq
          subst hy_eq
          have hyw' : y.1 = w := by simpa using hyw
          have hy_props := hs.freeProps y hy
          rw [hyw'] at hy_props
          have hmax_even : max minE 4 % 2 = 0 := by
            rcases Nat.le_total minE 4 with hle | hle
            · simp [Nat.max_eq_right hle]
            · simp [Nat.max_eq_left hle, hpf_props.2.2.2.1]
          exact ⟨hw_p, hw_N, by omega, hmax_even, hmax_le⟩
        · simp only [hyw, Bool.false_eq_true, ↓reduceIte] at hy_eq
          subst hy_eq
          exact hs.freeProps y hy
    · intro r hr hrN hrnk
      apply hs.remCursor r hr hrN
      intro hrk
      apply hrnk
      simp only [knownKeys, hnew_fst, List.mem_append] at hrk ⊢
      rcases hrk with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inr h)
  · intro hn5
    exact
      { omegaEq := hs.omegaEq
        e5Eq := hs.e5Eq
        fiveFixed := hs.fiveFixed
        cursorPos := hs.cursorPos
        cursorOdd := hs.cursorOdd
        keysNodup := hs.keysNodup
        fixedProps := hs.fixedProps
        freeProps := hs.freeProps
        remCursor := hs.remCursor
        v3Eq := hs.v3Eq
        v5Eq := hs.v5Eq
        mod8Eq := hs.mod8Eq
        forbidV5Valid := fun x hx => by
          rcases List.mem_cons.mp hx with rfl | hx_old
          · exact hn5
          · exact hs.forbidV5Valid x hx_old }

theorem sigma_prime_pow_gt_plus_one {r e : Nat} (hr : IsPrime r) (he : e ≥ 2) :
    (r + 1) * r ^ e < r * sigma (r ^ e) := by
  have hr2 := hr.1
  have hm := sigma_prime_pow_mul_sub r e hr
  have hrm1_sq : (r - 1) * (r + 1) + 1 = r ^ 2 := by
    have hr_eq : r = (r - 1) + 1 := by omega
    conv => rhs; rw [Nat.pow_two]; lhs; rw [hr_eq]
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_add, Nat.mul_one]
    omega
  have hlhs : (r - 1) * ((r + 1) * r ^ e) + r ^ e = r ^ (e + 2) := by
    calc (r - 1) * ((r + 1) * r ^ e) + r ^ e
        = ((r - 1) * (r + 1)) * r ^ e + 1 * r ^ e := by rw [Nat.mul_assoc, Nat.one_mul]
      _ = ((r - 1) * (r + 1) + 1) * r ^ e := by rw [← Nat.add_mul]
      _ = r ^ 2 * r ^ e := by rw [hrm1_sq]
      _ = r ^ (e + 2) := by rw [← Nat.pow_add, Nat.add_comm 2 e]
  have hrhs : (r - 1) * (r * sigma (r ^ e)) + r = r ^ (e + 2) := by
    calc (r - 1) * (r * sigma (r ^ e)) + r
        = r * ((r - 1) * sigma (r ^ e)) + r := by rw [Nat.mul_left_comm]
      _ = r * ((r - 1) * sigma (r ^ e) + 1) := by rw [Nat.mul_add, Nat.mul_one]
      _ = r * r ^ (e + 1) := by rw [hm]
      _ = r ^ (e + 2) := by rw [Nat.mul_comm, ← Nat.pow_succ]
  have hre_gt : r < r ^ e := by
    have hr_sq : r < r ^ 2 := by
      have : r * 1 < r * r := Nat.mul_lt_mul_of_pos_left hr2 (by omega)
      simpa [Nat.pow_two] using this
    exact Nat.lt_of_lt_of_le hr_sq (Nat.pow_le_pow_right (by omega) he)
  have hmul_lt : (r - 1) * ((r + 1) * r ^ e) < (r - 1) * (r * sigma (r ^ e)) := by omega
  exact Nat.lt_of_mul_lt_mul_left hmul_lt

theorem lbCursorBump_step {N : Nat} (hN : IsFriendOf10 N) {st : CertState} (hs : StateValid N st)
    {newCur : Nat}
    (hused1 : st.fixed.length + st.free.length + 1 = st.targetOmega)
    (hcur_ge : newCur ≥ st.cursor) (hcur_odd : newCur % 2 = 1)
    (hlt_lb : 5 * (listProdSigFixed st.fixed * listProdSigFixed st.free) <
      9 * (listProdPowList st.fixed * listProdPowList st.free))
    (hbump : (newCur - 2) * (9 * (listProdPowList st.fixed * listProdPowList st.free) -
        5 * (listProdSigFixed st.fixed * listProdSigFixed st.free)) ≤
      5 * (listProdSigFixed st.fixed * listProdSigFixed st.free)) :
    StateValid N { st with cursor := newCur } := by
  have hp := stateValid_partitions hN hs
  refine
    { omegaEq := hs.omegaEq
      e5Eq := hs.e5Eq
      fiveFixed := hs.fiveFixed
      cursorPos := by dsimp only; have := hs.cursorPos; omega
      cursorOdd := hcur_odd
      keysNodup := hs.keysNodup
      fixedProps := hs.fixedProps
      freeProps := hs.freeProps
      remCursor := ?_
      v3Eq := hs.v3Eq
      v5Eq := hs.v5Eq
      mod8Eq := hs.mod8Eq
      forbidV5Valid := hs.forbidV5Valid }
  intro r hr hrN hrnk
  have hr_cur := hs.remCursor r hr hrN hrnk
  have hr_ge7 : r ≥ 7 := by have := hs.cursorPos; omega
  have hr_odd : r % 2 = 1 := by
    rcases Nat.mod_two_eq_zero_or_one r with he | ho
    · exfalso; rcases hr.2 2 (Nat.dvd_of_mod_eq_zero he) with h1 | h2 <;> omega
    · exact ho
  by_cases hlt_new : newCur ≤ r
  · dsimp only; exact hlt_new
  exfalso
  have hr_le : r ≤ newCur - 2 := by omega
  have hrem_mem : (r, vp r N) ∈ remPairs N st := by
    simp only [remPairs, List.mem_filter, Bool.not_eq_true']
    have hrnk_old : ¬ (r ∈ knownKeys st) := by simpa [knownKeys] using hrnk
    exact ⟨(factorList_props N hN.1).2.2.2.2 r hr hrN, by simp [hrnk_old]⟩
  have hrem_eq : remPairs N st = [(r, vp r N)] := by
    have hact_len : (actualPe N st.free).length = st.free.length := List.length_map _
    have hfull := hp.2.2.1
    rw [List.length_append, List.length_append, hact_len] at hfull
    have hrem_len : (remPairs N st).length = 1 := by have := hs.omegaEq; omega
    cases hrp : remPairs N st with
    | nil => simp [hrp] at hrem_len
    | cons pe0 rest =>
      rw [hrp, List.length_cons] at hrem_len
      have hrest0 : rest = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst hrest0
      rw [hrp, List.mem_singleton] at hrem_mem
      simp [hrem_mem]
  have hpart := prod_partition_eq hN hs
  rw [hrem_eq] at hpart
  have hrp_pow : listProdPow [(r, vp r N)] = r ^ vp r N := by
    rw [listProdPow_cons]
    dsimp only
    have h0 : listProdPow [] = 1 := by decide
    rw [h0, Nat.mul_one]
  have hrp_sig : listProdSigma [(r, vp r N)] = sigma (r ^ vp r N) := by
    rw [listProdSigma_cons]
    dsimp only
    have h0 : listProdSigma [] = 1 := by decide
    rw [h0, Nat.mul_one]
  rw [hrp_pow] at hpart
  rw [hrp_sig] at hpart
  have hfl_r := (factorList_props N hN.1).2.2.2.2 r hr hrN
  have he_ge2 : vp r N ≥ 2 := (friend_factor_even hN hfl_r).2
  have hfix_sig_eq : listProdSigFixed st.fixed = listProdSigma st.fixed :=
    listProdSigFixed_eq (fixed_pairs_prime hs)
  have hfree_sig_eq : listProdSigFixed st.free = listProdSigma st.free :=
    listProdSigFixed_eq (free_pairs_prime hs)
  have hmono := free_pow_sigma_mono N st.free
    (fun pf hpf => ⟨(hs.freeProps pf hpf).1, (hs.freeProps pf hpf).2.2.2.2⟩)
  let lbNum := listProdSigFixed st.fixed * listProdSigFixed st.free
  let lbDen := listProdPowList st.fixed * listProdPowList st.free
  have hlt_lb' : 5 * lbNum < 9 * lbDen := hlt_lb
  have hbump' : (newCur - 2) * (9 * lbDen - 5 * lbNum) ≤ 5 * lbNum := hbump
  have hfix_sig_pos : listProdSigma st.fixed ≥ 1 := by
    have hgen : ∀ l : List (Nat × Nat), (∀ pe ∈ l, IsPrime pe.1) → listProdSigma l ≥ 1 := by
      intro l hl
      induction l with
      | nil => decide
      | cons x xs ih =>
        rw [listProdSigma_cons]
        have hx := hl x List.mem_cons_self
        have hsy : sigma (x.1 ^ x.2) > 0 := by
          rw [sigma_prime_pow x.1 x.2 hx]
          have hm : 1 ∈ (List.range (x.2 + 1)).map (fun i => x.1 ^ i) :=
            List.mem_map.mpr ⟨0, List.mem_range.mpr (Nat.zero_lt_succ _), Nat.pow_zero _⟩
          exact Nat.lt_of_lt_of_le (by decide : 0 < 1) (le_sum_of_mem hm)
        exact Nat.mul_pos hsy (ih (fun z hz => hl z (List.mem_cons_of_mem _ hz)))
    exact hgen st.fixed (fixed_pairs_prime hs)
  have hfix_pow_pos : listProdPow st.fixed ≥ 1 := listProdPow_list_pos (fixed_pairs_prime hs)
  have hfix_pp_pos : listProdSigma st.fixed * listProdPow st.fixed ≥ 1 :=
    Nat.mul_pos hfix_sig_pos hfix_pow_pos
  have hfree_act_le : (listProdSigma st.fixed * listProdPow st.fixed) *
      (listProdSigma st.free * listProdPow (actualPe N st.free)) ≤
      (listProdSigma st.fixed * listProdPow st.fixed) *
      (listProdSigma (actualPe N st.free) * listProdPow st.free) :=
    Nat.mul_le_mul_left _ hmono
  have hmid_pos : (listProdSigma st.fixed * listProdPow st.fixed) *
      (listProdSigma st.free * listProdPow (actualPe N st.free)) ≥ 1 := by
    have hfree_sig_pos : listProdSigma st.free ≥ 1 := by
      have hgen : ∀ l : List (Nat × Nat), (∀ pe ∈ l, IsPrime pe.1) → listProdSigma l ≥ 1 := by
        intro l hl
        induction l with
        | nil => decide
        | cons x xs ih =>
          rw [listProdSigma_cons]
          have hx := hl x List.mem_cons_self
          have hsy : sigma (x.1 ^ x.2) > 0 := by
            rw [sigma_prime_pow x.1 x.2 hx]
            have hm : 1 ∈ (List.range (x.2 + 1)).map (fun i => x.1 ^ i) :=
              List.mem_map.mpr ⟨0, List.mem_range.mpr (Nat.zero_lt_succ _), Nat.pow_zero _⟩
            exact Nat.lt_of_lt_of_le (by decide : 0 < 1) (le_sum_of_mem hm)
          exact Nat.mul_pos hsy (ih (fun z hz => hl z (List.mem_cons_of_mem _ hz)))
      exact hgen st.free (free_pairs_prime hs)
    have hact_pow_pos : listProdPow (actualPe N st.free) ≥ 1 := by
      refine listProdPow_list_pos ?_
      intro pe hpe; rcases List.mem_map.mp hpe with ⟨pf, hpf, rfl⟩; exact (hs.freeProps pf hpf).1
    exact Nat.mul_pos hfix_pp_pos (Nat.mul_pos hfree_sig_pos hact_pow_pos)
  have hr_gt := sigma_prime_pow_gt_plus_one hr he_ge2
  have heq1 : N * (lbNum * (r + 1)) =
      ((listProdSigma st.fixed * listProdPow st.fixed) *
        (listProdSigma st.free * listProdPow (actualPe N st.free))) * ((r + 1) * r ^ vp r N) := by
    have hlbn : lbNum = listProdSigma st.fixed * listProdSigma st.free := by
      dsimp [lbNum]; rw [hfix_sig_eq, hfree_sig_eq]
    rw [hlbn]
    conv => lhs; lhs; rw [← hpart.1]
    simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
  have heq2 : sigma N * (lbDen * r) =
      ((listProdSigma st.fixed * listProdPow st.fixed) *
        (listProdSigma (actualPe N st.free) * listProdPow st.free)) * (r * sigma (r ^ vp r N)) := by
    have hlbd : lbDen = listProdPow st.fixed * listProdPow st.free := rfl
    rw [hlbd]
    conv => lhs; lhs; rw [← hpart.2]
    simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
  have hstrict_sig : N * (lbNum * (r + 1)) < sigma N * (lbDen * r) := by
    rw [heq1, heq2]
    calc ((listProdSigma st.fixed * listProdPow st.fixed) *
          (listProdSigma st.free * listProdPow (actualPe N st.free))) * ((r + 1) * r ^ vp r N)
        < ((listProdSigma st.fixed * listProdPow st.fixed) *
          (listProdSigma st.free * listProdPow (actualPe N st.free))) * (r * sigma (r ^ vp r N)) :=
          Nat.mul_lt_mul_of_pos_left hr_gt hmid_pos
      _ ≤ ((listProdSigma st.fixed * listProdPow st.fixed) *
          (listProdSigma (actualPe N st.free) * listProdPow st.free)) * (r * sigma (r ^ vp r N)) :=
          Nat.mul_le_mul_right _ hfree_act_le
  have h95 : 5 * (lbNum * (r + 1)) < 9 * (lbDen * r) := by
    have hmul : N * (5 * (lbNum * (r + 1))) < N * (9 * (lbDen * r)) := by
      calc N * (5 * (lbNum * (r + 1))) = 5 * (N * (lbNum * (r + 1))) := Nat.mul_left_comm _ _ _
        _ < 5 * (sigma N * (lbDen * r)) := Nat.mul_lt_mul_of_pos_left hstrict_sig (by decide)
        _ = (5 * sigma N) * (lbDen * r) := (Nat.mul_assoc _ _ _).symm
        _ = (9 * N) * (lbDen * r) := by rw [hN.2.2]
        _ = N * (9 * (lbDen * r)) := by rw [Nat.mul_assoc, Nat.mul_left_comm]
    exact Nat.lt_of_mul_lt_mul_left hmul
  have hdiff_le : r * (9 * lbDen - 5 * lbNum) ≤ (newCur - 2) * (9 * lbDen - 5 * lbNum) :=
    Nat.mul_le_mul_right _ hr_le
  have hmul_eq : 5 * (lbNum * (r + 1)) = 5 * lbNum * r + 5 * lbNum := by
    dsimp only [lbNum]
    simp only [Nat.mul_add, Nat.mul_one, Nat.mul_assoc]
  have hdiff_eq : r * (9 * lbDen - 5 * lbNum) + 5 * lbNum * r = 9 * (lbDen * r) := by
    rw [Nat.mul_sub, Nat.mul_comm r (9 * lbDen), Nat.mul_comm r (5 * lbNum)]
    have hle_mul : 5 * lbNum * r ≤ 9 * lbDen * r := Nat.mul_le_mul_right r (Nat.le_of_lt hlt_lb')
    have hrhs_eq : 9 * lbDen * r = 9 * (lbDen * r) := Nat.mul_assoc 9 lbDen r
    omega
  omega

theorem branchPrime5_step {N : Nat} (hN : IsFriendOf10 N) {st : CertState} (hs : StateValid N st)
    {cap : Nat} {cands : List (Nat × PrattCert × CertTree)} {wits : List Witness5}
    (hused1 : st.fixed.length + st.free.length + 1 = st.targetOmega)
    (hv5_lt : st.v5Fixed < st.e5 - 1)
    (hfree5 : st.free.all (fun pf => pf.1 % 5 != 1 || pf.1 ∈ st.forbidV5) = true)
    (hcur_odd : st.cursor % 2 = 1) (hcap_ge : cap ≥ st.cursor)
    (hrange : checkRange5 (nextMod10Eq1 st.cursor) cap (knownKeys st) (knownKeys st ++ cands.map Prod.fst) wits = true) :
    (StateValid N { st with cursor := if cap % 2 == 0 then cap + 1 else cap }) ∨
    (∃ q cert ch, (q, cert, ch) ∈ cands ∧
      StateValid N { st with free := (q, 2) :: st.free, cursor := q + 2 }) := by
  by_cases hex : ∃ r, IsPrime r ∧ r ∣ N ∧ ¬ (r ∈ knownKeys st) ∧ r < cap
  · right
    rcases hex with ⟨r, hr, hrN, hrnk, hrcap⟩
    have hp := stateValid_partitions hN hs
    have hrem_mem : (r, vp r N) ∈ remPairs N st := by
      simp only [remPairs, List.mem_filter, Bool.not_eq_true']
      exact ⟨(factorList_props N hN.1).2.2.2.2 r hr hrN, by simp [hrnk]⟩
    have hrem_eq : remPairs N st = [(r, vp r N)] := by
      have hact_len : (actualPe N st.free).length = st.free.length := List.length_map _
      have hfull := hp.2.2.1
      rw [List.length_append, List.length_append, hact_len] at hfull
      have hrem_len : (remPairs N st).length = 1 := by have := hs.omegaEq; omega
      cases hrp : remPairs N st with
      | nil => simp [hrp] at hrem_len
      | cons pe0 rest =>
        rw [hrp, List.length_cons] at hrem_len
        have hrest0 : rest = [] := List.eq_nil_of_length_eq_zero (by omega)
        subst hrest0
        rw [hrp, List.mem_singleton] at hrem_mem
        simp [hrem_mem]
    have hpart := prod_partition_eq hN hs
    rw [hrem_eq] at hpart
    have hrem_sig_eq : listProdSigma [(r, vp r N)] = sigma (r ^ vp r N) := by
      rw [listProdSigma_cons]
      dsimp only
      have h0 : listProdSigma [] = 1 := by decide
      rw [h0, Nat.mul_one]
    rw [hrem_sig_eq] at hpart
    have hsig_pos_f : listProdSigma st.fixed ≥ 1 := by
      have hgen : ∀ l : List (Nat × Nat), (∀ pe ∈ l, IsPrime pe.1) → listProdSigma l ≥ 1 := by
        intro l hl
        induction l with
        | nil => decide
        | cons x xs ih =>
          rw [listProdSigma_cons]
          have hx := hl x List.mem_cons_self
          have hsy : sigma (x.1 ^ x.2) > 0 := by
            rw [sigma_prime_pow x.1 x.2 hx]
            have hm : 1 ∈ (List.range (x.2 + 1)).map (fun i => x.1 ^ i) :=
              List.mem_map.mpr ⟨0, List.mem_range.mpr (Nat.zero_lt_succ _), Nat.pow_zero _⟩
            exact Nat.lt_of_lt_of_le (by decide : 0 < 1) (le_sum_of_mem hm)
          exact Nat.mul_pos hsy (ih (fun z hz => hl z (List.mem_cons_of_mem _ hz)))
      exact hgen st.fixed (fixed_pairs_prime hs)
    have hsig_r_pos : sigma (r ^ vp r N) > 0 := by
      rw [sigma_prime_pow r (vp r N) hr]
      have hm : 1 ∈ (List.range (vp r N + 1)).map (fun i => r ^ i) :=
        List.mem_map.mpr ⟨0, List.mem_range.mpr (Nat.zero_lt_succ _), Nat.pow_zero _⟩
      exact Nat.lt_of_lt_of_le (by decide : 0 < 1) (le_sum_of_mem hm)
    have hvp5_sig : vp 5 (sigma N) = vp 5 (listProdSigma st.fixed) +
        vp 5 (listProdSigma (actualPe N st.free)) + vp 5 (sigma (r ^ vp r N)) := by
      rw [← hpart.2, vp_mul prime_five (Nat.mul_pos hsig_pos_f (listProdSigma_actualPe_pos hs)) hsig_r_pos,
        vp_mul prime_five hsig_pos_f (listProdSigma_actualPe_pos hs)]
    have hvp5_fix : vp 5 (listProdSigma st.fixed) = st.v5Fixed := by
      rw [vp_sigma_of_prime_lists prime_five st.fixed (fixed_pairs_prime hs), hs.v5Eq]
      have h5_zero : ∀ pe ∈ st.fixed, pe.1 = 5 → vp 5 (sigma (pe.1 ^ pe.2)) = 0 := by
        intro pe _ h5
        rw [h5]
        have hsy : sigma (5 ^ pe.2) > 0 := by
          rw [sigma_prime_pow 5 pe.2 prime_five]
          have h1 : 1 ∈ (List.range (pe.2 + 1)).map (fun i => 5 ^ i) :=
            List.mem_map.mpr ⟨0, List.mem_range.mpr (Nat.zero_lt_succ _), Nat.pow_zero _⟩
          exact Nat.lt_of_lt_of_le (by decide : 0 < 1) (le_sum_of_mem h1)
        have hnd : ¬ (5 ∣ sigma (5 ^ pe.2)) := by
          have hmul := sigma_prime_pow_mul_sub 5 pe.2 prime_five
          have h5p : 5 ∣ 5 ^ (pe.2 + 1) := dvd_self_pow_pos (by omega)
          intro hd; rcases hd with ⟨t, ht⟩; rcases h5p with ⟨u, hu⟩; omega
        exact (vp_unique prime_five hsy (by simp) (by simp [hnd])).symm
      have hgen : ∀ l : List (Nat × Nat), (∀ pe ∈ l, pe.1 = 5 → vp 5 (sigma (pe.1 ^ pe.2)) = 0) →
          (l.map (fun pe => vp 5 (sigma (pe.1 ^ pe.2)))).sum =
          ((l.filter (fun pe => pe.1 != 5)).map (fun pe => vp 5 (sigma (pe.1 ^ pe.2)))).sum := by
        intro l hl
        induction l with
        | nil => simp
        | cons pe xs ih =>
          simp only [List.map_cons, List.sum_cons, List.filter_cons]
          have hrest := ih (fun z hz => hl z (List.mem_cons_of_mem _ hz))
          by_cases h5 : pe.1 = 5
          · have hb : (pe.1 != 5) = false := by simp [h5]
            have h0 := hl pe List.mem_cons_self h5
            simp [hb, h0, hrest]
          · have hb : (pe.1 != 5) = true := by simp [h5]
            simp [hb, hrest]
      exact hgen st.fixed h5_zero
    have hvp5_act : vp 5 (listProdSigma (actualPe N st.free)) = 0 := by
      rw [vp_sigma_of_prime_lists prime_five (actualPe N st.free)
        (fun pe h => by rcases List.mem_map.mp h with ⟨pf, hpf, rfl⟩; exact (hs.freeProps pf hpf).1)]
      exact free_vp5_sum_eq_zero hN hs hfree5
    have hv5 := vp_sigma_friend_5 hN
    rw [← hs.e5Eq] at hv5
    have hvp5_r : vp 5 (sigma (r ^ vp r N)) ≥ 1 := by omega
    have h5dvd_r : 5 ∣ sigma (r ^ vp r N) :=
      Nat.dvd_trans (dvd_self_pow_pos hvp5_r) (vp_pow_dvd 5 (sigma (r ^ vp r N)) (by decide) hsig_r_pos).1
    have hr_ne5 : r ≠ 5 := by
      intro h5; apply hrnk; simp only [knownKeys, List.mem_append]
      exact Or.inl (h5 ▸ List.mem_map.mpr ⟨(5, st.e5), hs.fiveFixed, rfl⟩)
    have hr_ne0_5 : r % 5 ≠ 0 := by
      intro h0
      rcases hr.2 5 (Nat.dvd_of_mod_eq_zero h0) with h1 | h5eq
      · have := hr.1; omega
      · exact hr_ne5 h5eq.symm
    have hr_mod5 : r % 5 = 1 := by
      by_cases h1 : r % 5 = 1
      · exact h1
      · exfalso
        have hfl_r := (factorList_props N hN.1).2.2.2.2 r hr hrN
        have heven_r := (friend_factor_even hN hfl_r).1
        have he2 : vp r N = 2 * (vp r N / 2) := by omega
        apply not_dvd_sigma_of_mod5_ne1 hr hr_ne0_5 h1
        rwa [← he2]
    have hr_cur : st.cursor ≤ r := hs.remCursor r hr hrN hrnk
    have hr_odd : r % 2 = 1 := by
      have := hs.cursorPos
      rcases Nat.mod_two_eq_zero_or_one r with he | ho
      · exfalso; rcases hr.2 2 (Nat.dvd_of_mod_eq_zero he) with h1 | h2 <;> omega
      · exact ho
    have hr_mod10 : r % 10 = 1 := by omega
    have hphi_sub : ∀ q, IsPrime q → q ≥ 7 → q ∣ phi5Val r → q = r ∨ q ∈ knownKeys st := by
      intro q hqp hq7 hqdvd
      have hqN := phi5_prime_dvd_N hN hr hrN hr_mod5 h5dvd_r hqp hq7 hqdvd
      by_cases hqk : q ∈ knownKeys st
      · exact Or.inr hqk
      · left
        have hq_mem : (q, vp q N) ∈ remPairs N st := by
          simp only [remPairs, List.mem_filter, Bool.not_eq_true']
          exact ⟨(factorList_props N hN.1).2.2.2.2 q hqp hqN, by simp [hqk]⟩
        rw [hrem_eq, List.mem_singleton] at hq_mem
        exact congrArg Prod.fst hq_mem
    have hsound := checkRange5_sound (nextMod10Eq1_mod10 st.cursor) hrange r
      (nextMod10Eq1_le_of_mod10 hr_cur hr_mod10) hrcap hr_mod10 hr hphi_sub
    have hmem_cands : r ∈ cands.map Prod.fst := by
      rcases List.mem_append.mp hsound with hk | hc
      · exact absurd hk hrnk
      · exact hc
    rcases List.mem_map.mp hmem_cands with ⟨⟨q, cert, ch⟩, hqc, hqfst⟩
    dsimp only at hqfst
    refine ⟨q, cert, ch, hqc, ?_⟩
    rw [hqfst]
    have hfl_q := (factorList_props N hN.1).2.2.2.2 r hr hrN
    have heven_q := friend_factor_even hN hfl_q
    have hnod_keys : (knownKeys { st with free := (r, 2) :: st.free, cursor := r + 2 }).Nodup := by
      simp only [knownKeys, List.map_cons]
      have hdisj := List.nodup_append.mp hs.keysNodup
      apply List.nodup_append.mpr
      refine ⟨hdisj.1, List.nodup_cons.mpr ⟨?_, hdisj.2.1⟩, ?_⟩
      · intro hm; exact hrnk (List.mem_append_right _ hm)
      · intro x hx1 y hx2 hxy
        subst hxy
        rcases List.mem_cons.mp hx2 with rfl | hx2'
        · exact hrnk (List.mem_append_left _ hx1)
        · exact hdisj.2.2 x hx1 x hx2' rfl
    refine
      { omegaEq := hs.omegaEq
        e5Eq := hs.e5Eq
        fiveFixed := hs.fiveFixed
        cursorPos := by dsimp only; have := hs.cursorPos; omega
        cursorOdd := by dsimp only; omega
        keysNodup := hnod_keys
        fixedProps := hs.fixedProps
        freeProps := fun pf hpf => by
          rcases List.mem_cons.mp hpf with rfl | hpf_old
          · exact ⟨hr, hrN, by omega, by change 2 % 2 = 0; decide, heven_q.2⟩
          · exact hs.freeProps pf hpf_old
        remCursor := fun r' hr' hr'N hr'nk => by
          have hr'_not_old : ¬ (r' ∈ knownKeys st) := by
            intro hrk
            simp only [knownKeys, List.mem_append, List.map_cons, List.mem_cons] at hrk hr'nk
            rcases hrk with h | h
            · exact hr'nk (Or.inl h)
            · exact hr'nk (Or.inr (Or.inr h))
          have hr'_ne : r' ≠ r := by
            intro heq; apply hr'nk
            simp only [knownKeys, List.map_cons, List.mem_append, List.mem_cons]
            exact Or.inr (Or.inl heq)
          have hr'_mem : (r', vp r' N) ∈ remPairs N st := by
            simp only [remPairs, List.mem_filter, Bool.not_eq_true']
            exact ⟨(factorList_props N hN.1).2.2.2.2 r' hr' hr'N, by simp [hr'_not_old]⟩
          rw [hrem_eq, List.mem_singleton] at hr'_mem
          exact absurd (congrArg Prod.fst hr'_mem) hr'_ne
        v3Eq := hs.v3Eq
        v5Eq := hs.v5Eq
        mod8Eq := hs.mod8Eq
        forbidV5Valid := hs.forbidV5Valid }
  · left
    refine
      { omegaEq := hs.omegaEq
        e5Eq := hs.e5Eq
        fiveFixed := hs.fiveFixed
        cursorPos := by dsimp only; have := hs.cursorPos; by_cases h2 : (cap % 2 == 0) = true <;> simp [h2] <;> omega
        cursorOdd := by dsimp only; by_cases h2 : (cap % 2 == 0) = true <;> simp_all <;> omega
        keysNodup := hs.keysNodup
        fixedProps := hs.fixedProps
        freeProps := hs.freeProps
        remCursor := ?_
        v3Eq := hs.v3Eq
        v5Eq := hs.v5Eq
        mod8Eq := hs.mod8Eq
        forbidV5Valid := hs.forbidV5Valid }
    intro r hr hrN hrnk
    have hrcap : ¬ (r < cap) := fun hlt => hex ⟨r, hr, hrN, hrnk, hlt⟩
    have hr_cur := hs.remCursor r hr hrN hrnk
    have hr_odd : r % 2 = 1 := by
      have := hs.cursorPos
      rcases Nat.mod_two_eq_zero_or_one r with he | ho
      · exfalso; rcases hr.2 2 (Nat.dvd_of_mod_eq_zero he) with h1 | h2 <;> omega
      · exact ho
    dsimp only
    by_cases h2 : (cap % 2 == 0) = true
    · have h2' : cap % 2 = 0 := by simpa using h2
      simp only [h2, ↓reduceIte]; omega
    · simp only [h2, Bool.false_eq_true, ↓reduceIte]; omega

mutual
  def certTreeSize : CertTree → Nat
    | .ubPrune _ _ => 1
    | .lbPrune => 1
    | .v3Overflow => 1
    | .v3Missing => 1
    | .v5Overflow => 1
    | .v5Missing => 1
    | .mod4Prune => 1
    | .mod8Prune => 1
    | .forceOverflow _ _ _ _ => 1
    | .forceFactor _ _ _ _ ch => 1 + certTreeSize ch
    | .orderRefute _ _ => 1
    | .splitFree _ cF cI => 1 + certTreeSize cF + certTreeSize cI
    | .branchPrime _ cands _ tail => 1 + certCandsSize cands + certTreeSize tail
    | .v5SplitOverflow _ _ ch => 1 + certTreeSize ch
    | .v5SplitForce _ _ cForce cForbid => 1 + certTreeSize cForce + certTreeSize cForbid
    | .lbCursorBump _ ch => 1 + certTreeSize ch
    | .branchPrime5 _ cands _ tail => 1 + certCandsSize cands + certTreeSize tail
    | .magPrune _ _ => 1

  def certCandsSize : List (Nat × PrattCert × CertTree) → Nat
    | [] => 0
    | (_, _, ch) :: rest => certTreeSize ch + certCandsSize rest
end

theorem magPrune_sound {N bound : Nat} (hN : IsFriendOf10 N) (hBound : bound > 0 → N ≤ bound)
    {st : CertState} (hs : StateValid N st)
    {remBounds : List Nat} {wits : List (Nat × Nat)}
    (hchk : (if bound == 0 then false
      else
        let used := st.fixed.length + st.free.length
        if used > st.targetOmega then false
        else
          let rem := st.targetOmega - used
          let known := st.fixed.map Prod.fst ++ st.free.map Prod.fst
          checkUbBounds st.cursor rem remBounds known wits &&
            let baseLb := listProdPowList st.fixed * listProdPowList st.free * prodNat remBounds * prodNat remBounds
            let hasFourth := st.fixed.any (fun pe => pe.1 ≥ 11 && pe.2 ≥ 4) ||
                             st.free.any (fun pf => pf.1 ≥ 11 && pf.2 ≥ 4)
            let lb := if hasFourth then baseLb else baseLb * 121
            decide (bound < lb)) = true) :
    False := by
  by_cases hb0 : bound == 0
  · simp [hb0] at hchk
  · have hbound_pos : bound > 0 := by simp at hb0; omega
    have hN_le := hBound hbound_pos
    have hp := stateValid_partitions hN hs
    have hused_le := hp.2.2.2.2.1
    have hnot_gt : ¬ (st.fixed.length + st.free.length > st.targetOmega) := by omega
    simp only [hb0, Bool.false_eq_true, ↓reduceIte, hnot_gt, Bool.and_eq_true, decide_eq_true_eq] at hchk
    rcases hchk with ⟨hub, hineq⟩
    unfold checkUbBounds at hub
    simp only [Bool.and_eq_true, beq_iff_eq] at hub
    rcases hub with ⟨⟨⟨hlen_rb, hpw_rb⟩, hall_rb⟩, hlast⟩
    have hpw_rb' : remBounds.Pairwise (· < ·) := pairwiseLtNat_iff.mp hpw_rb
    have hall_rb' : ∀ b ∈ remBounds, b ≥ st.cursor ∧ ¬ (b ∈ knownKeys st) := by
      intro b hb
      have ha := List.all_eq_true.mp hall_rb b hb
      rcases Bool.and_eq_true _ _ |>.mp ha with ⟨ha1, ha2⟩
      refine ⟨decide_eq_true_eq.mp ha1, fun h => ?_⟩
      simp [knownKeys] at h ha2
      rcases h with ⟨x, hx⟩ | ⟨x, hx⟩
      · exact ha2.1 x hx
      · exact ha2.2 x hx
    have hb_ge2 : ∀ b ∈ remBounds, b ≥ 2 := fun b hb => by
      have := (hall_rb' b hb).1; have := hs.cursorPos; omega
    have hprops := factorList_props N hN.1
    have hrem_p_le : prodNat remBounds ≤ listProdP (remPairs N st) := by
      rw [← listProd_fst_eq_listProdP]
      cases hgl : remBounds.getLast? with
      | none =>
        have hrb_nil : remBounds = [] := List.getLast?_eq_none_iff.mp hgl
        rw [hrb_nil]; simp only [prodNat]
        have hgen : ∀ l : List Nat, (∀ x ∈ l, x ≥ 1) → listProd l ≥ 1 := by
          intro l hl; induction l with
          | nil => decide
          | cons x xs ih =>
            rw [listProd_cons]
            exact Nat.mul_pos (hl x List.mem_cons_self) (ih fun z hz => hl z (List.mem_cons_of_mem _ hz))
        exact hgen ((remPairs N st).map Prod.fst) (fun r hr => by
          rcases List.mem_map.mp hr with ⟨pe, hpe, rfl⟩
          exact Nat.lt_of_lt_of_le (by decide : 0 < 2) (hprops.2.2.1 pe (List.mem_filter.mp hpe).1).1.1)
      | some last =>
        rw [hgl] at hlast
        have hpw_rem : ((remPairs N st).map Prod.fst).Pairwise (· < ·) := by
          unfold remPairs
          exact pairwiseLt_map_fst_of_pairwise (pairwise_filter hprops.2.2.2.1)
        have hlen_rem : remBounds.length = ((remPairs N st).map Prod.fst).length := by
          have := hp.2.2.1
          have hact_len : (actualPe N st.free).length = st.free.length := List.length_map _
          rw [List.length_append, List.length_append, hact_len] at this
          have := hs.omegaEq
          rw [List.length_map]
          omega
        have hblast : ∀ b ∈ remBounds, b ≤ last := by
          intro b hb
          have := List.getLast?_eq_some_iff.mp hgl
          rcases this with ⟨pref, hpref⟩
          rw [hpref] at hpw_rb' hb
          rcases List.mem_append.mp hb with hbp | hbl
          · have hd := (List.pairwise_append.mp hpw_rb').2.2 b hbp last List.mem_cons_self
            omega
          · simp only [List.mem_singleton] at hbl; omega
        have hrange_sound := checkRangeComp_sound hs.cursorOdd hlast
        have hsub_rem : ∀ r ∈ (remPairs N st).map Prod.fst, r ≤ last → r ∈ remBounds := by
          intro r hr hrl
          rcases List.mem_map.mp hr with ⟨pe, hpe, rfl⟩
          have hpe_fl := (List.mem_filter.mp hpe).1
          have hnot_kn : ¬ (pe.1 ∈ knownKeys st) := by
            have hb := (List.mem_filter.mp hpe).2; simpa using hb
          have hpe_p := hprops.2.2.1 pe hpe_fl
          have hpe_dvd : pe.1 ∣ N := Nat.dvd_trans (dvd_self_pow_pos hpe_p.2.1) hpe_p.2.2.1
          have hpe_cur : st.cursor ≤ pe.1 := hs.remCursor pe.1 hpe_p.1 hpe_dvd hnot_kn
          have hpe_odd : pe.1 % 2 = 1 := by
            have := hs.cursorPos
            rcases Nat.mod_two_eq_zero_or_one pe.1 with he | ho
            · exfalso
              have hd2 : 2 ∣ pe.1 := Nat.dvd_of_mod_eq_zero he
              rcases hpe_p.1.2 2 hd2 with h1' | h2' <;> omega
            · exact ho
          have hin := hrange_sound pe.1 hpe_cur (by omega) hpe_p.1 hpe_odd
          rcases List.mem_append.mp hin with hk | hrb
          · exact absurd hk hnot_kn
          · exact hrb
        exact pairwiseLt_prod_le hpw_rb' hpw_rem hlen_rem hb_ge2 hblast hsub_rem
    have hrem_even : ∀ pe ∈ remPairs N st, pe.1 ≥ 5 ∧ pe.2 ≥ 2 := by
      intro pe hpe
      have hmem := (List.mem_filter.mp hpe).1
      have hpe_p := hprops.2.2.1 pe hmem
      have hdvd : pe.1 ∣ N := Nat.dvd_trans (dvd_self_pow_pos hpe_p.2.1) hpe_p.2.2.1
      exact ⟨friend_least_prime_five hN hpe_p.1 hdvd, (friend_factor_even hN hmem).2⟩
    have hfree_pow_le : ∀ l : List (Nat × Nat), (∀ pf ∈ l, IsPrime pf.1 ∧ pf.2 ≤ vp pf.1 N) →
        listProdPow l ≤ listProdPow (actualPe N l) := by
      intro l hl
      induction l with
      | nil => simp [actualPe]
      | cons pf xs ih =>
        have hpf := hl pf List.mem_cons_self
        have hp_ge1 : pf.1 ≥ 1 := by have := hpf.1.1; omega
        simp only [actualPe, List.map_cons]
        rw [listProdPow_cons, listProdPow_cons]
        exact Nat.mul_le_mul (Nat.pow_le_pow_right hp_ge1 hpf.2)
          (ih fun z hz => hl z (List.mem_cons_of_mem _ hz))
    have hrem_sq_le : ∀ l : List (Nat × Nat), (∀ pe ∈ l, pe.1 ≥ 5 ∧ pe.2 ≥ 2) →
        listProdP l * listProdP l ≤ listProdPow l := by
      intro l hl
      induction l with
      | nil =>
        have ha : listProdP [] = 1 := by decide
        have hb : listProdPow [] = 1 := by decide
        simp [ha, hb]
      | cons pe xs ih =>
        have hpe := hl pe List.mem_cons_self
        rw [listProdP_cons, listProdPow_cons]
        have hmul_eq : (pe.1 * listProdP xs) * (pe.1 * listProdP xs) =
            (pe.1 * pe.1) * (listProdP xs * listProdP xs) := by
          simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
        have hsq_le : pe.1 * pe.1 ≤ pe.1 ^ pe.2 := by
          rw [← Nat.pow_two]; exact Nat.pow_le_pow_right (by omega) hpe.2
        rw [hmul_eq]
        exact Nat.mul_le_mul hsq_le (ih fun z hz => hl z (List.mem_cons_of_mem _ hz))
    have hpart := prod_partition_eq hN hs
    have hbase_le : listProdPowList st.fixed * listProdPowList st.free * prodNat remBounds * prodNat remBounds ≤ N := by
      rw [listProdPowList_eq, listProdPowList_eq, ← hpart.1]
      have hfr := hfree_pow_le st.free (fun pf hpf => ⟨(hs.freeProps pf hpf).1, (hs.freeProps pf hpf).2.2.2.2⟩)
      have hrm : prodNat remBounds * prodNat remBounds ≤ listProdPow (remPairs N st) :=
        Nat.le_trans (Nat.mul_le_mul hrem_p_le hrem_p_le) (hrem_sq_le (remPairs N st) hrem_even)
      calc listProdPow st.fixed * listProdPow st.free * prodNat remBounds * prodNat remBounds
          = listProdPow st.fixed * listProdPow st.free * (prodNat remBounds * prodNat remBounds) := by
            rw [Nat.mul_assoc]
        _ ≤ listProdPow st.fixed * listProdPow (actualPe N st.free) * listProdPow (remPairs N st) :=
            Nat.mul_le_mul (Nat.mul_le_mul_left _ hfr) hrm
    by_cases hfourth : (st.fixed.any (fun pe => pe.1 ≥ 11 && pe.2 ≥ 4) ||
        st.free.any (fun pf => pf.1 ≥ 11 && pf.2 ≥ 4)) = true
    · simp only [hfourth, ↓reduceIte, listProdPowList_eq] at hineq hbase_le
      omega
    · have hfourth_false : (st.fixed.any (fun pe => pe.1 ≥ 11 && pe.2 ≥ 4) ||
          st.free.any (fun pf => pf.1 ≥ 11 && pf.2 ≥ 4)) = false := by
        cases h : (st.fixed.any (fun pe => pe.1 ≥ 11 && pe.2 ≥ 4) ||
            st.free.any (fun pf => pf.1 ≥ 11 && pf.2 ≥ 4)) with
        | false => rfl
        | true => exact absurd h hfourth
      simp only [hfourth_false, Bool.false_eq_true, ↓reduceIte] at hineq
      have hfix_not4 : ∀ pe ∈ st.fixed, ¬ (pe.1 ≥ 11 ∧ pe.2 ≥ 4) := by
        intro pe hpe ⟨h1, h2⟩
        have hall : st.fixed.any (fun x => x.1 ≥ 11 && x.2 ≥ 4) = true :=
          List.any_eq_true.mpr ⟨pe, hpe, by simp [h1, h2]⟩
        simp [hall] at hfourth_false
      have hfree_not4 : ∀ pf ∈ st.free, ¬ (pf.1 ≥ 11 ∧ pf.2 ≥ 4) := by
        intro pf hpf ⟨h1, h2⟩
        have hall : st.free.any (fun x => x.1 ≥ 11 && x.2 ≥ 4) = true :=
          List.any_eq_true.mpr ⟨pf, hpf, by simp [h1, h2]⟩
        simp [hall] at hfourth_false
      rcases friend_has_fourth_power hN with ⟨r, hr, hr11, hr4⟩
      have hr_dvd : r ∣ N := Nat.dvd_trans (dvd_self_pow_pos (by decide : 4 ≥ 1)) hr4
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
      have hr_fl := hprops.2.2.2.2 r hr hr_dvd
      have hr_full := (hp.2.2.2.1 (r, vp r N)).mpr hr_fl
      have hbonus_le : (listProdPow st.fixed * listProdPow st.free * (prodNat remBounds * prodNat remBounds)) * 121 ≤ N := by
        rw [← hpart.1]
        rcases List.mem_append.mp hr_full with h12 | hrem_r
        · rcases List.mem_append.mp h12 with hfix_r | hact_r
          · have heq_vp := (hs.fixedProps (r, vp r N) hfix_r).2.2.1
            exact absurd ⟨hr11, hr_vp4⟩ (hfix_not4 (r, vp r N) hfix_r)
          · rcases List.mem_map.mp hact_r with ⟨pf, hpf_mem, hpf_eq⟩
            have hpf_fst : pf.1 = r := congrArg Prod.fst hpf_eq
            have hpf_prop := hs.freeProps pf hpf_mem
            have hpf_lt4 : pf.2 < 4 :=
              Nat.lt_of_not_le (fun hge => hfree_not4 pf hpf_mem ⟨hpf_fst ▸ hr11, hge⟩)
            have hpf_e2 : pf.2 = 2 := by omega
            have hpf_plus2 : pf.2 + 2 ≤ vp pf.1 N := by rw [hpf_fst, hpf_e2]; omega
            have hfree_bonus : ∀ l : List (Nat × Nat), (∀ qf ∈ l, IsPrime qf.1 ∧ qf.2 ≤ vp qf.1 N) →
                (∃ qf ∈ l, qf.1 ≥ 11 ∧ qf.2 + 2 ≤ vp qf.1 N) →
                listProdPow l * 121 ≤ listProdPow (actualPe N l) := by
              intro l hl hex
              induction l with
              | nil => rcases hex with ⟨_, hm, _⟩; cases hm
              | cons qf xs ih =>
                have hqf := hl qf List.mem_cons_self
                have hq_ge1 : qf.1 ≥ 1 := by have := hqf.1.1; omega
                simp only [actualPe, List.map_cons]
                rw [listProdPow_cons, listProdPow_cons]
                rcases hex with ⟨tg, htg_mem, htg11, htg2⟩
                rcases List.mem_cons.mp htg_mem with htg_eq | htg_xs
                · rw [htg_eq] at htg11 htg2
                  have h121 : (121 : Nat) = 11 ^ 2 := by decide
                  have hpow_b : qf.1 ^ qf.2 * 121 ≤ qf.1 ^ vp qf.1 N := by
                    calc qf.1 ^ qf.2 * 121
                        = qf.1 ^ qf.2 * 11 ^ 2 := by rw [h121]
                      _ ≤ qf.1 ^ qf.2 * qf.1 ^ 2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left htg11 2)
                      _ = qf.1 ^ (qf.2 + 2) := (Nat.pow_add _ _ _).symm
                      _ ≤ qf.1 ^ vp qf.1 N := Nat.pow_le_pow_right hq_ge1 htg2
                  have hxs := hfree_pow_le xs (fun z hz => hl z (List.mem_cons_of_mem _ hz))
                  calc (qf.1 ^ qf.2 * listProdPow xs) * 121
                      = (qf.1 ^ qf.2 * 121) * listProdPow xs := Nat.mul_right_comm _ _ _
                    _ ≤ qf.1 ^ vp qf.1 N * listProdPow (actualPe N xs) := Nat.mul_le_mul hpow_b hxs
                · have ih_res := ih (fun z hz => hl z (List.mem_cons_of_mem _ hz)) ⟨tg, htg_xs, htg11, htg2⟩
                  calc (qf.1 ^ qf.2 * listProdPow xs) * 121
                      = qf.1 ^ qf.2 * (listProdPow xs * 121) := Nat.mul_assoc _ _ _
                    _ ≤ qf.1 ^ vp qf.1 N * listProdPow (actualPe N xs) :=
                        Nat.mul_le_mul (Nat.pow_le_pow_right hq_ge1 hqf.2) ih_res
            have hfb := hfree_bonus st.free (fun pf hpf => ⟨(hs.freeProps pf hpf).1, (hs.freeProps pf hpf).2.2.2.2⟩)
              ⟨pf, hpf_mem, hpf_fst ▸ hr11, hpf_plus2⟩
            have hrm : prodNat remBounds * prodNat remBounds ≤ listProdPow (remPairs N st) :=
              Nat.le_trans (Nat.mul_le_mul hrem_p_le hrem_p_le) (hrem_sq_le (remPairs N st) hrem_even)
            calc (listProdPow st.fixed * listProdPow st.free * (prodNat remBounds * prodNat remBounds)) * 121
                = (listProdPow st.fixed * (listProdPow st.free * 121)) * (prodNat remBounds * prodNat remBounds) := by
                  simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
              _ ≤ (listProdPow st.fixed * listProdPow (actualPe N st.free)) * listProdPow (remPairs N st) :=
                  Nat.mul_le_mul (Nat.mul_le_mul_left _ hfb) hrm
        · have hrem_bonus : ∀ l : List (Nat × Nat), (∀ pe ∈ l, pe.1 ≥ 5 ∧ pe.2 ≥ 2) →
              (∃ pe ∈ l, pe.1 ≥ 11 ∧ pe.2 ≥ 4) →
              (listProdP l * listProdP l) * 121 ≤ listProdPow l := by
            intro l hl hex
            induction l with
            | nil => rcases hex with ⟨_, hm, _⟩; cases hm
            | cons pe xs ih =>
              have hpe := hl pe List.mem_cons_self
              rw [listProdP_cons, listProdPow_cons]
              have hmul_eq : (pe.1 * listProdP xs) * (pe.1 * listProdP xs) =
                  (pe.1 * pe.1) * (listProdP xs * listProdP xs) := by
                simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
              rw [hmul_eq]
              rcases hex with ⟨tg, htg_mem, htg11, htg4⟩
              rcases List.mem_cons.mp htg_mem with htg_eq | htg_xs
              · rw [htg_eq] at htg11 htg4
                have h121 : (121 : Nat) = 11 ^ 2 := by decide
                have hpow_b : (pe.1 * pe.1) * 121 ≤ pe.1 ^ pe.2 := by
                  calc (pe.1 * pe.1) * 121
                      = (pe.1 * pe.1) * 11 ^ 2 := by rw [h121]
                    _ = pe.1 ^ 2 * 11 ^ 2 := by rw [← Nat.pow_two]
                    _ ≤ pe.1 ^ 2 * pe.1 ^ 2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left htg11 2)
                    _ = pe.1 ^ 4 := by rw [← Nat.pow_add]
                    _ ≤ pe.1 ^ pe.2 := Nat.pow_le_pow_right (by omega) htg4
                have hxs := hrem_sq_le xs (fun z hz => hl z (List.mem_cons_of_mem _ hz))
                calc ((pe.1 * pe.1) * (listProdP xs * listProdP xs)) * 121
                    = ((pe.1 * pe.1) * 121) * (listProdP xs * listProdP xs) := Nat.mul_right_comm _ _ _
                  _ ≤ pe.1 ^ pe.2 * listProdPow xs := Nat.mul_le_mul hpow_b hxs
              · have ih_res := ih (fun z hz => hl z (List.mem_cons_of_mem _ hz)) ⟨tg, htg_xs, htg11, htg4⟩
                have hsq_le : pe.1 * pe.1 ≤ pe.1 ^ pe.2 := by
                  rw [← Nat.pow_two]; exact Nat.pow_le_pow_right (by omega) hpe.2
                calc ((pe.1 * pe.1) * (listProdP xs * listProdP xs)) * 121
                    = (pe.1 * pe.1) * ((listProdP xs * listProdP xs) * 121) := Nat.mul_assoc _ _ _
                  _ ≤ pe.1 ^ pe.2 * listProdPow xs := Nat.mul_le_mul hsq_le ih_res
          have hfr := hfree_pow_le st.free (fun pf hpf => ⟨(hs.freeProps pf hpf).1, (hs.freeProps pf hpf).2.2.2.2⟩)
          have hrb := hrem_bonus (remPairs N st) hrem_even ⟨(r, vp r N), hrem_r, hr11, hr_vp4⟩
          have hrm : (prodNat remBounds * prodNat remBounds) * 121 ≤ listProdPow (remPairs N st) :=
            Nat.le_trans (Nat.mul_le_mul_right 121 (Nat.mul_le_mul hrem_p_le hrem_p_le)) hrb
          calc (listProdPow st.fixed * listProdPow st.free * (prodNat remBounds * prodNat remBounds)) * 121
              = (listProdPow st.fixed * listProdPow st.free) * ((prodNat remBounds * prodNat remBounds) * 121) := by
                exact Nat.mul_assoc _ _ _
            _ ≤ (listProdPow st.fixed * listProdPow (actualPe N st.free)) * listProdPow (remPairs N st) :=
                Nat.mul_le_mul (Nat.mul_le_mul_left _ hfr) hrm
      simp only [listProdPowList_eq, Nat.mul_assoc] at hineq hbonus_le
      omega

theorem certTreeSize_mem_lt_cands {cands : List (Nat × PrattCert × CertTree)} {q : Nat}
    {cert : PrattCert} {ch : CertTree} (hmem : (q, cert, ch) ∈ cands) :
    certTreeSize ch ≤ certCandsSize cands := by
  induction cands with
  | nil => cases hmem
  | cons hd rest ih =>
    rcases hd with ⟨q', c', ch'⟩
    simp only [certCandsSize]
    rcases List.mem_cons.mp hmem with h1 | h2
    · cases h1; omega
    · have := ih h2; omega

theorem checkBranchCandsBound_mem {bound : Nat} {st : CertState} {cands : List (Nat × PrattCert × CertTree)}
    {q : Nat} {cert : PrattCert} {ch : CertTree}
    (hchk : checkBranchCandsBound bound st cands = true) (hmem : (q, cert, ch) ∈ cands) :
    checkPratt q cert = true ∧
      checkCertBound bound { st with free := (q, 2) :: st.free, cursor := q + 2 } ch = true := by
  induction cands with
  | nil => cases hmem
  | cons hd rest ih =>
    rcases hd with ⟨q', c', ch'⟩
    unfold checkBranchCandsBound at hchk
    simp only [Bool.and_eq_true] at hchk
    rcases List.mem_cons.mp hmem with h1 | h2
    · cases h1; exact ⟨hchk.1.1, hchk.1.2⟩
    · exact ih hchk.2 h2

theorem checkCertBound_sound {N bound : Nat} (hN : IsFriendOf10 N)
    (hBound : bound > 0 → N ≤ bound) :
    ∀ (t : CertTree) (st : CertState), StateValid N st → checkCertBound bound st t = true → False := by
  have hstrong : ∀ sz (t : CertTree), certTreeSize t ≤ sz →
      ∀ (st : CertState), StateValid N st → checkCertBound bound st t = true → False := by
    intro sz
    induction sz using Nat.strongRecOn with
    | ind sz ih =>
      intro t hsz st hs hchk
      cases t with
      | ubPrune remBounds wits =>
        unfold checkCertBound at hchk
        exact ubPrune_sound hN hs hchk
      | lbPrune =>
        unfold checkCertBound at hchk
        exact lbPrune_sound hN hs hchk
      | v3Overflow =>
        unfold checkCertBound at hchk
        exact v3Overflow_sound hN hs hchk
      | v3Missing =>
        unfold checkCertBound at hchk
        exact v3Missing_sound hN hs hchk
      | v5Overflow =>
        unfold checkCertBound at hchk
        exact v5Overflow_sound hN hs hchk
      | v5Missing =>
        unfold checkCertBound at hchk
        exact v5Missing_sound hN hs hchk
      | mod4Prune =>
        unfold checkCertBound at hchk
        exact mod4Prune_sound hN hs hchk
      | mod8Prune =>
        unfold checkCertBound at hchk
        exact mod8Prune_sound hN hs hchk
      | forceOverflow p e q cert =>
        unfold checkCertBound at hchk
        exact forceOverflow_sound hN hs hchk
      | forceFactor p e q cert child =>
        unfold checkCertBound at hchk
        by_cases hge : st.fixed.length + st.free.length ≥ st.targetOmega
        · simp [hge] at hchk
        · simp only [hge, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne,
            Bool.not_eq_true', beq_iff_eq] at hchk
          rcases hchk with ⟨⟨⟨⟨⟨⟨hmem, hq5⟩, _⟩, hnot_kn⟩, hcert⟩, hdvd⟩, hchild⟩
          have hqN := force_prime_dvd_N hN hs hmem hq5 ⟨cert, hcert⟩ hdvd
          have hfl_q := (factorList_props N hN.1).2.2.2.2 q hqN.1 hqN.2
          have heven_q := friend_factor_even hN hfl_q
          have hnot_kn' : ¬ (q ∈ knownKeys st) := by simpa [knownKeys] using hnot_kn
          have hchild_valid : StateValid N { st with free := (q, 2) :: st.free } :=
            { omegaEq := hs.omegaEq
              e5Eq := hs.e5Eq
              fiveFixed := hs.fiveFixed
              cursorPos := hs.cursorPos
              cursorOdd := hs.cursorOdd
              keysNodup := by
                simp only [knownKeys, List.map_cons]
                have hdisj := List.nodup_append.mp hs.keysNodup
                apply List.nodup_append.mpr
                refine ⟨hdisj.1, List.nodup_cons.mpr ⟨fun hm => hnot_kn' (List.mem_append_right _ hm), hdisj.2.1⟩, ?_⟩
                intro x hx1 y hx2 hxy
                subst hxy
                rcases List.mem_cons.mp hx2 with rfl | hx2'
                · exact hnot_kn' (List.mem_append_left _ hx1)
                · exact hdisj.2.2 x hx1 x hx2' rfl
              fixedProps := hs.fixedProps
              freeProps := fun pf hpf => by
                rcases List.mem_cons.mp hpf with rfl | hpf_old
                · exact ⟨hqN.1, hqN.2, by omega, by change 2 % 2 = 0; decide, heven_q.2⟩
                · exact hs.freeProps pf hpf_old
              remCursor := fun r hr hrN hrnk => by
                apply hs.remCursor r hr hrN
                intro hrk
                simp only [knownKeys, List.mem_append, List.map_cons, List.mem_cons] at hrk hrnk
                rcases hrk with h | h
                · exact hrnk (Or.inl h)
                · exact hrnk (Or.inr (Or.inr h))
              v3Eq := hs.v3Eq
              v5Eq := hs.v5Eq
              mod8Eq := hs.mod8Eq
              forbidV5Valid := hs.forbidV5Valid }
          have hlt : certTreeSize child < sz := by simp only [certTreeSize] at hsz; omega
          exact ih (certTreeSize child) hlt child (Nat.le_refl _) _ hchild_valid hchild
      | orderRefute p reasons =>
        unfold checkCertBound at hchk
        exact orderRefute_sound hN hs hchk
      | splitFree p childFixed childInc =>
        unfold checkCertBound at hchk
        cases hfind : st.free.find? (fun pf => pf.1 == p) with
        | none => simp [hfind] at hchk
        | some pf =>
          rcases pf with ⟨p', minE⟩
          have hp_eq : p' = p := by
            have hb := List.find?_eq_some_iff_append.mp hfind
            simpa using hb.1
          subst hp_eq
          simp only [hfind, Bool.and_eq_true] at hchk
          have hstep := splitFree_step_valid hN hs hfind
          by_cases he : vp p' N = minE
          · have hlt : certTreeSize childFixed < sz := by simp only [certTreeSize] at hsz; omega
            exact ih (certTreeSize childFixed) hlt childFixed (Nat.le_refl _) _ (hstep.1 he) hchk.1
          · have hlt : certTreeSize childInc < sz := by simp only [certTreeSize] at hsz; omega
            exact ih (certTreeSize childInc) hlt childInc (Nat.le_refl _) _ (hstep.2 he) hchk.2
      | branchPrime cap cands wits tailUb =>
        unfold checkCertBound at hchk
        simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hchk
        rcases hchk with ⟨⟨⟨⟨⟨⟨hcur_odd, hcap_ge⟩, _⟩, hall_cands⟩, hrange⟩, hcands⟩, htail⟩
        have hall_cands' : ∀ q ∈ cands.map Prod.fst, st.cursor ≤ q ∧ q < cap ∧ ¬ (q ∈ knownKeys st) := by
          intro q hq
          have ha := List.all_eq_true.mp hall_cands q hq
          simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at ha
          exact ⟨ha.1.1, ha.1.2, by simpa [knownKeys] using ha.2⟩
        have hcands_p : ∀ q cert ch, (q, cert, ch) ∈ cands → IsPrime q := fun q cert ch hmem =>
          isPrime_of_checkPratt (checkBranchCandsBound_mem hcands hmem).1
        have hstep := branchPrime_step_valid hN hs hcur_odd hcap_ge hall_cands' hrange hcands_p
        rcases hstep with hs_tail | ⟨q, cert, ch, hmem, hs_cand⟩
        · have hlt : certTreeSize tailUb < sz := by simp only [certTreeSize] at hsz; omega
          have htail' : checkCertBound bound { st with cursor := if (cap % 2 == 0) = true then cap + 1 else cap } tailUb = true := by
            by_cases h2 : cap % 2 = 0
            · have hb : (cap % 2 == 0) = true := by simp [h2]
              simpa [h2, hb] using htail
            · have hb : (cap % 2 == 0) = false := by simp [h2]
              simpa [h2, hb] using htail
          exact ih (certTreeSize tailUb) hlt tailUb (Nat.le_refl _) _ hs_tail htail'
        · have hch_chk := (checkBranchCandsBound_mem hcands hmem).2
          have hmem_sz := certTreeSize_mem_lt_cands hmem
          have hlt : certTreeSize ch < sz := by simp only [certTreeSize] at hsz; omega
          exact ih (certTreeSize ch) hlt ch (Nat.le_refl _) _ hs_cand hch_chk
      | v5SplitOverflow w qs childForbid =>
        unfold checkCertBound at hchk
        simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hchk
        rcases hchk with ⟨⟨⟨⟨⟨hw_free, hw5⟩, hpw⟩, hall⟩, hlen_gt⟩, hch⟩
        have hstep := v5SplitOverflow_step hN hs hw_free hw5 hpw hall hlen_gt
        have hlt : certTreeSize childForbid < sz := by simp only [certTreeSize] at hsz; omega
        exact ih (certTreeSize childForbid) hlt childForbid (Nat.le_refl _) _ hstep hch
      | v5SplitForce w qs childForce childForbid =>
        unfold checkCertBound at hchk
        cases hfind : st.free.find? (fun pf => pf.1 == w) with
        | none => simp [hfind] at hchk
        | some pf =>
          rcases pf with ⟨w', minE⟩
          have hw_eq : w' = w := by
            have hb := List.find?_eq_some_iff_append.mp hfind
            simpa using hb.1
          subst hw_eq
          simp only [hfind, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hchk
          rcases hchk with ⟨⟨⟨⟨⟨hw5, hpw⟩, hall⟩, _⟩, hc_force⟩, hc_forb⟩
          have hstep := v5SplitForce_step hN hs hfind hw5 hpw hall
          by_cases h5 : 5 ∣ sigma (w' ^ vp w' N)
          · have hlt : certTreeSize childForce < sz := by simp only [certTreeSize] at hsz; omega
            exact ih (certTreeSize childForce) hlt childForce (Nat.le_refl _) _ (hstep.1 h5) hc_force
          · have hlt : certTreeSize childForbid < sz := by simp only [certTreeSize] at hsz; omega
            exact ih (certTreeSize childForbid) hlt childForbid (Nat.le_refl _) _ (hstep.2 h5) hc_forb
      | lbCursorBump newCur child =>
        unfold checkCertBound at hchk
        simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hchk
        rcases hchk with ⟨⟨⟨⟨⟨hused1, hcur_ge⟩, hcur_odd⟩, hlt_lb⟩, hbump⟩, hch⟩
        have hstep := lbCursorBump_step hN hs hused1 hcur_ge hcur_odd hlt_lb hbump
        have hlt : certTreeSize child < sz := by simp only [certTreeSize] at hsz; omega
        exact ih (certTreeSize child) hlt child (Nat.le_refl _) _ hstep hch
      | branchPrime5 cap cands wits tailUb =>
        unfold checkCertBound at hchk
        simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hchk
        rcases hchk with ⟨⟨⟨⟨⟨⟨⟨⟨⟨hused1, hv5_lt⟩, hfree5⟩, hcur_odd⟩, hcap_ge⟩, _⟩, _⟩, hrange⟩, hcands⟩, htail⟩
        have hstep := branchPrime5_step hN hs hused1 hv5_lt hfree5 hcur_odd hcap_ge hrange
        rcases hstep with hs_tail | ⟨q, cert, ch, hmem, hs_cand⟩
        · have hlt : certTreeSize tailUb < sz := by simp only [certTreeSize] at hsz; omega
          have htail' : checkCertBound bound { st with cursor := if (cap % 2 == 0) = true then cap + 1 else cap } tailUb = true := by
            by_cases h2 : cap % 2 = 0
            · have hb : (cap % 2 == 0) = true := by simp [h2]
              simpa [h2, hb] using htail
            · have hb : (cap % 2 == 0) = false := by simp [h2]
              simpa [h2, hb] using htail
          exact ih (certTreeSize tailUb) hlt tailUb (Nat.le_refl _) _ hs_tail htail'
        · have hch_chk := (checkBranchCandsBound_mem hcands hmem).2
          have hmem_sz := certTreeSize_mem_lt_cands hmem
          have hlt : certTreeSize ch < sz := by simp only [certTreeSize] at hsz; omega
          exact ih (certTreeSize ch) hlt ch (Nat.le_refl _) _ hs_cand hch_chk
      | magPrune remBounds wits =>
        unfold checkCertBound at hchk
        exact magPrune_sound hN hBound hs hchk
  exact fun t st hs hchk => hstrong (certTreeSize t) t (Nat.le_refl _) st hs hchk

theorem checkCert_sound {N : Nat} (hN : IsFriendOf10 N) :
    ∀ (t : CertTree) (st : CertState), StateValid N st → checkCert st t = true → False :=
  fun t st hs hchk => checkCertBound_sound hN (fun h => by omega) t st hs hchk

def rootState (k e5 : Nat) : CertState :=
  { targetOmega := k
    fixed := [(5, e5)]
    free := []
    cursor := 7
    e5 := e5
    v3Fixed := 0
    v5Fixed := 0
    mod8Fixed := sigmaPowFast 5 e5 % 8
    forbidV5 := [] }

theorem rootStateValid {N k : Nat} (hN : IsFriendOf10 N) (hk : (factorList N).length = k) :
    StateValid N (rootState k (vp 5 N)) := by
  have hprops := factorList_props N hN.1
  have h5_dvd : 5 ∣ N := friend_div_five hN
  have h5_fl := hprops.2.2.2.2 5 prime_five h5_dvd
  have h5_even : vp 5 N % 2 = 0 := (friend_factor_even hN h5_fl).1
  have h5_ge2 : vp 5 N ≥ 2 := (friend_factor_even hN h5_fl).2
  refine
    { omegaEq := hk.symm
      e5Eq := rfl
      fiveFixed := List.mem_cons_self
      cursorPos := by change 7 ≥ 7; decide
      cursorOdd := by change 7 % 2 = 1; decide
      keysNodup := by simp [rootState, knownKeys]
      fixedProps := fun pe hpe => by
        simp only [rootState, List.mem_singleton] at hpe
        subst hpe
        exact ⟨prime_five, h5_dvd, rfl, h5_ge2⟩
      freeProps := fun pf hpf => by simp [rootState] at hpf
      remCursor := fun p hp hpN hnk => by
        have hge5 := friend_least_prime_five hN hp hpN
        have hne5 : p ≠ 5 := by
          intro h5
          apply hnk
          simp [rootState, knownKeys, h5]
        have hne6 : p ≠ 6 := by
          intro h6
          rcases hp.2 2 (by rw [h6]; decide) with h1 | h2 <;> omega
        change 7 ≤ p
        omega
      v3Eq := by simp [rootState]
      v5Eq := by simp [rootState]
      mod8Eq := by
        simp only [rootState]
        have hs1 : listProdSigma [(5, vp 5 N)] = sigma (5 ^ vp 5 N) := by
          rw [listProdSigma_cons]
          have h0 : listProdSigma [] = 1 := by decide
          rw [h0, Nat.mul_one]
        rw [hs1, sigmaPowFast_eq prime_five]
      forbidV5Valid := fun _ h => by cases h }

theorem friend_e5_bound_of_omega {N : Nat} (hN : IsFriendOf10 N) :
    vp 5 N % 2 = 0 ∧ vp 5 N ≥ 2 ∧
      vp 5 N ≤ 1 + ((factorList N).length - 1) * ((factorList N).length - 2) := by
  have hprops := factorList_props N hN.1
  have h5_fl := hprops.2.2.2.2 5 prime_five (friend_div_five hN)
  have heven := friend_factor_even hN h5_fl
  have hvp5 := vp_sigma_friend_five_bound hN
  dsimp only at hvp5
  have hsub : (factorList N).length - 1 - 1 = (factorList N).length - 2 := by omega
  have hmono := Nat.mul_le_mul hvp5.2 (Nat.sub_le_sub_right hvp5.2 1)
  rw [hsub] at hmono
  omega

end Solitary10

