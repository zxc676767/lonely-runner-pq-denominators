/-!
# Lonely Runner Loneliness Times of Denominator `p * q`

Zero-dependency Lean 4.16.0 formalization of all core results in:
"Loneliness Times of Denominator pq in the Lonely Runner Conjecture:
Exact Characterization for q = 3, Tight/Non-Tight Dichotomy, and Effective Thresholds".

Every theorem is constructive and uses only standard kernel axioms (`propext`, `Quot.sound`),
with zero `sorry`, zero `Classical.choice`, and zero `Lean.ofReduceBool`.
-/

namespace LonelyRunnerPQ

/-! ## Core Definitions -/

/-- Scaled circular distance to the nearest multiple of `m`:
    for `m > 0`, `circDist x m / m = ‖x / m‖`. -/
def circDist (x m : Nat) : Nat :=
  if x % m ≤ m - x % m then x % m else m - x % m

/-- Elementary primality predicate (zero external dependencies). -/
def IsPrime (p : Nat) : Prop :=
  p ≥ 2 ∧ ∀ d : Nat, d ∣ p → d = 1 ∨ d = p

/-- A single runner of speed `v` is lonely for `q` total runners at rational time `a / m`. -/
def IsLonelySpeed (q a m v : Nat) : Prop :=
  q * circDist (a * v) m ≥ m

/-- A list of speeds `vs` is lonely for `q` total runners at rational time `a / m`. -/
def IsLonelyTuple (q a m : Nat) (vs : List Nat) : Prop :=
  ∀ v ∈ vs, IsLonelySpeed q a m v

/-! ## Elementary Arithmetic & Constructive Bézout Helpers (Zero Dependencies) -/

theorem dvd_sub_nat {d a b : Nat} (ha : d ∣ a) (hb : d ∣ b) : d ∣ (a - b) := by
  rcases ha with ⟨k1, hk1⟩
  rcases hb with ⟨k2, hk2⟩
  refine ⟨k1 - k2, ?_⟩
  rw [hk1, hk2, Nat.mul_sub_left_distrib]

theorem le_of_mul_le_mul_right_nat {a b c : Nat} (h : a * c ≤ b * c) (hc : c > 0) : a ≤ b := by
  rw [Nat.mul_comm a c, Nat.mul_comm b c] at h
  exact Nat.le_of_mul_le_mul_left h hc

theorem lt_of_mul_lt_mul_left_nat {a b c : Nat} (h : c * a < c * b) : a < b := by
  rcases Decidable.em (a < b) with hlt | hge
  · exact hlt
  · exfalso
    have hle : b ≤ a := Nat.le_of_not_lt hge
    have hmul : c * b ≤ c * a := Nat.mul_le_mul_left c hle
    exact Nat.not_le_of_gt h hmul

theorem div_lt_of_lt_mul_nat {a b c : Nat} (_hb : b > 0) (h : a < b * c) : a / b < c := by
  rcases Decidable.em (a / b < c) with hlt | hge
  · exact hlt
  · exfalso
    have hle : c ≤ a / b := Nat.le_of_not_lt hge
    have h1 : b * c ≤ b * (a / b) := Nat.mul_le_mul_left b hle
    have h2 : b * (a / b) ≤ a := Nat.le_trans (Nat.le_add_right _ _) (Nat.le_of_eq (Nat.div_add_mod a b))
    exact Nat.not_le_of_gt h (Nat.le_trans h1 h2)

theorem gcd_add_self_left_nat (a b : Nat) : Nat.gcd (a + b) a = Nat.gcd a b := by
  rw [Nat.gcd_comm, Nat.gcd_rec]
  have hmod : (a + b) % a = b % a := Nat.add_mod_left a b
  rw [hmod, ← Nat.gcd_rec, Nat.gcd_comm]

/-- Constructive extended Euclidean algorithm on `Nat`. -/
def extGcd (a b : Nat) : Int × Int :=
  if h : b = 0 then
    (1, 0)
  else
    have : a % b < b := Nat.mod_lt a (Nat.pos_of_ne_zero h)
    let p := extGcd b (a % b)
    (p.2, p.1 - ((a / b : Nat) : Int) * p.2)
termination_by b

/-- Constructive Bézout identity: `(Nat.gcd a b : Int) = a * x + b * y`. -/
theorem extGcd_spec (a b : Nat) :
    (Nat.gcd a b : Int) = (a : Int) * (extGcd a b).1 + (b : Int) * (extGcd a b).2 := by
  unfold extGcd
  rcases Decidable.em (b = 0) with h | h
  · subst h
    simp [Nat.gcd_zero_right]
  · simp only [h, ↓reduceDIte]
    have hlt : a % b < b := Nat.mod_lt a (Nat.pos_of_ne_zero h)
    have ih := extGcd_spec b (a % b)
    have hgcd : Nat.gcd a b = Nat.gcd b (a % b) := by
      rw [Nat.gcd_comm, Nat.gcd_rec, Nat.gcd_comm]
    rw [hgcd, ih]
    have hdm : (a : Int) = (b : Int) * ((a / b : Nat) : Int) + ((a % b : Nat) : Int) := by
      have hnat := Nat.div_add_mod a b
      have : ((b * (a / b) + a % b : Nat) : Int) = (a : Int) := by exact_mod_cast hnat
      rw [Int.ofNat_add, Int.ofNat_mul] at this
      omega
    have h1 : (b : Int) * ((extGcd b (a % b)).1 - ((a / b : Nat) : Int) * (extGcd b (a % b)).2) =
        (b : Int) * (extGcd b (a % b)).1 - ((b : Int) * ((a / b : Nat) : Int)) * (extGcd b (a % b)).2 := by
      rw [Int.mul_sub, Int.mul_assoc]
    have h2 : (a : Int) * (extGcd b (a % b)).2 =
        ((b : Int) * ((a / b : Nat) : Int)) * (extGcd b (a % b)).2 + ((a % b : Nat) : Int) * (extGcd b (a % b)).2 := by
      conv => lhs; rw [hdm]
      rw [Int.add_mul]
    rw [h1, h2]
    omega
termination_by b

/-- Euclid's lemma (constructive via `extGcd`): if `gcd(p, D) = 1` and `p ∣ a * D`, then `p ∣ a`. -/
theorem dvd_of_gcd_one_mul {p a D : Nat} (hcop : Nat.gcd p D = 1) (hdvd : p ∣ a * D) : p ∣ a := by
  have hbez := extGcd_spec p D
  rw [hcop] at hbez
  rcases hdvd with ⟨k, hk⟩
  -- a = a * (p * x + D * y) = p * (a * x + k * y)
  let x := (extGcd p D).1
  let y := (extGcd p D).2
  have ha_int : (a : Int) = (p : Int) * ((a : Int) * x + (k : Int) * y) := by
    have h1 : (a : Int) * 1 = (a : Int) * ((p : Int) * x + (D : Int) * y) := by
      rw [← hbez]; simp
    have h2 : (a : Int) * (D : Int) = (p : Int) * (k : Int) := by
      exact_mod_cast hk
    rw [Int.mul_one] at h1
    rw [Int.mul_add] at h1
    have h3 : (a : Int) * ((p : Int) * x) = (p : Int) * ((a : Int) * x) := by
      rw [← Int.mul_assoc, Int.mul_comm (a : Int) (p : Int), Int.mul_assoc]
    have h4 : (a : Int) * ((D : Int) * y) = (p : Int) * ((k : Int) * y) := by
      rw [← Int.mul_assoc, h2, Int.mul_assoc]
    rw [h3, h4, ← Int.mul_add] at h1
    exact h1
  have hpdvd_int : (p : Int) ∣ (a : Int) := ⟨(a : Int) * x + (k : Int) * y, ha_int⟩
  exact Int.ofNat_dvd.mp hpdvd_int

/-- Coprimality to both `p` and `q` implies coprimality to `p * q` (constructive). -/
theorem gcd_mul_eq_one {a p q : Nat} (hp : Nat.gcd a p = 1) (hq : Nat.gcd a q = 1) :
    Nat.gcd a (p * q) = 1 := by
  let g := Nat.gcd a (p * q)
  have hga : g ∣ a := Nat.gcd_dvd_left a (p * q)
  have hgpq : g ∣ p * q := Nat.gcd_dvd_right a (p * q)
  have hcop_gp : Nat.gcd g p = 1 := by
    have h1 : Nat.gcd g p ∣ a := Nat.dvd_trans (Nat.gcd_dvd_left g p) hga
    have h2 : Nat.gcd g p ∣ p := Nat.gcd_dvd_right g p
    have h3 : Nat.gcd g p ∣ Nat.gcd a p := Nat.dvd_gcd h1 h2
    rw [hp] at h3
    exact Nat.dvd_one.mp h3
  have hgq : g ∣ q := dvd_of_gcd_one_mul hcop_gp (by rwa [Nat.mul_comm] at hgpq)
  have hgd : g ∣ Nat.gcd a q := Nat.dvd_gcd hga hgq
  rw [hq] at hgd
  exact Nat.dvd_one.mp hgd

/-! ## Basic Helper Lemmas for `circDist` -/

theorem circDist_eq_zero_of_dvd {x m : Nat} (hdvd : m ∣ x) : circDist x m = 0 := by
  unfold circDist
  have hmod : x % m = 0 := Nat.mod_eq_zero_of_dvd hdvd
  rw [hmod]
  simp

theorem circDist_ge_iff {x m c : Nat} (hm : m > 0) :
    circDist x m ≥ c ↔ c ≤ x % m ∧ x % m + c ≤ m := by
  unfold circDist
  have hlt : x % m < m := Nat.mod_lt x hm
  have hle_m : x % m ≤ m := Nat.le_of_lt hlt
  rcases Decidable.em (x % m ≤ m - x % m) with h | h
  · simp only [h, ↓reduceIte]
    constructor
    · intro hc
      refine ⟨hc, ?_⟩
      have h1 : x % m + x % m ≤ m := Nat.add_le_of_le_sub hle_m h
      have h2 : x % m + c ≤ x % m + x % m := Nat.add_le_add_left hc (x % m)
      exact Nat.le_trans h2 h1
    · exact fun ⟨h1, _⟩ => h1
  · simp only [h, ↓reduceIte]
    have hgt : m - x % m < x % m := Nat.lt_of_not_ge h
    constructor
    · intro hc
      refine ⟨Nat.le_trans hc (Nat.le_of_lt hgt), ?_⟩
      have h1 : c + x % m ≤ m := Nat.add_le_of_le_sub hle_m hc
      rwa [Nat.add_comm] at h1
    · intro ⟨_, h2⟩
      rw [Nat.add_comm] at h2
      exact Nat.le_sub_of_add_le h2

theorem circDist_mul_left (k x m : Nat) :
    circDist (k * x) (k * m) = k * circDist x m := by
  unfold circDist
  rw [Nat.mul_mod_mul_left]
  rcases Decidable.em (k = 0) with hk | hk
  · subst hk; simp
  · have hsub : k * m - k * (x % m) = k * (m - x % m) := (Nat.mul_sub_left_distrib k m (x % m)).symm
    rw [hsub]
    rcases Decidable.em (x % m ≤ m - x % m) with hle | hle
    · have hle' : k * (x % m) ≤ k * (m - x % m) := Nat.mul_le_mul_left k hle
      simp [hle, hle']
    · have hle' : ¬ (k * (x % m) ≤ k * (m - x % m)) := by
        intro h
        exact hle (Nat.le_of_mul_le_mul_left h (Nat.pos_of_ne_zero hk))
      simp [hle, hle']

theorem circDist_mod (x m : Nat) : circDist (x % m) m = circDist x m := by
  unfold circDist
  rw [Nat.mod_mod]

/-! ## Theorem 1: Exact Necessary and Sufficient Characterization for `q = 3` -/

/-- **Theorem 1 (Necessity):** If `3 * p ∣ v`, then for every integer `a`,
    the circular distance of `a * v / (3 * p)` to `ℤ` is `0 < 1/3`. -/
theorem q3_necessity (p v a : Nat) (hp : p ≥ 1) (hdvd : 3 * p ∣ v) :
    circDist (a * v) (3 * p) = 0 ∧ 3 * circDist (a * v) (3 * p) < 3 * p := by
  have hdvd' : 3 * p ∣ a * v := Nat.dvd_trans hdvd (Nat.dvd_mul_left v a)
  have h0 : circDist (a * v) (3 * p) = 0 := circDist_eq_zero_of_dvd hdvd'
  exact ⟨h0, by omega⟩

/-- **Theorem 1 (Case 1, `3 ∤ v1` and `3 ∤ v2`):**
    Taking `a = p` gives a loneliness time `p / (3 * p) = 1/3` for all `p ≥ 1`. -/
theorem q3_non_mult_three (p v1 v2 : Nat) (_hp : p ≥ 1)
    (h1 : ¬ (3 ∣ v1)) (h2 : ¬ (3 ∣ v2)) :
    3 * circDist (p * v1) (3 * p) ≥ 3 * p ∧
    3 * circDist (p * v2) (3 * p) ≥ 3 * p := by
  have helper : ∀ v : Nat, ¬ (3 ∣ v) → 3 * circDist (p * v) (3 * p) ≥ 3 * p := by
    intro v hv
    have hm : 3 * p = p * 3 := Nat.mul_comm 3 p
    rw [hm, circDist_mul_left]
    have hmod : v % 3 = 1 ∨ v % 3 = 2 := by
      have hne : v % 3 ≠ 0 := fun h => hv (Nat.dvd_of_mod_eq_zero h)
      have hlt : v % 3 < 3 := Nat.mod_lt v (by omega)
      omega
    have hcd : circDist v 3 = 1 := by
      unfold circDist
      rcases hmod with h | h <;> rw [h] <;> decide
    rw [hcd]
    omega
  exact ⟨helper v1 h1, helper v2 h2⟩

/-- **Equilateral Arc Lemma:** For all `p ≥ 1` and `r : Nat`, among the three
    equally spaced residues `r % (3*p)`, `(r + p) % (3*p)`, `(r + 2*p) % (3*p)`,
    at least one lies in the closed interval `[p, 2*p]`. -/
theorem equilateral_arc_hit (p r : Nat) (hp : p ≥ 1) :
    (p ≤ r % (3 * p) ∧ r % (3 * p) ≤ 2 * p) ∨
    (p ≤ (r + p) % (3 * p) ∧ (r + p) % (3 * p) ≤ 2 * p) ∨
    (p ≤ (r + 2 * p) % (3 * p) ∧ (r + 2 * p) % (3 * p) ≤ 2 * p) := by
  have h3p : 3 * p > 0 := by omega
  have hlt : r % (3 * p) < 3 * p := Nat.mod_lt r h3p
  rcases Decidable.em (r % (3 * p) < p) with h1 | h1
  · right; left
    have hmod : (r + p) % (3 * p) = r % (3 * p) + p := by
      rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : p < 3 * p)]
      exact Nat.mod_eq_of_lt (by omega)
    exact ⟨by omega, by omega⟩
  · rcases Decidable.em (r % (3 * p) ≤ 2 * p) with h2 | h2
    · left; exact ⟨by omega, by omega⟩
    · right; right
      have hmod : (r + 2 * p) % (3 * p) = r % (3 * p) - p := by
        have hstep : (r + 2 * p) % (3 * p) = (r % (3 * p) + 2 * p) % (3 * p) := by
          rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : 2 * p < 3 * p)]
        rw [hstep]
        have heq : r % (3 * p) + 2 * p = (r % (3 * p) - p) + 3 * p := by omega
        rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      exact ⟨by omega, by omega⟩

/-- **Midpoint Bound:** For all `p ≥ 2`, `3 * (p / 2) ≥ p` and `circDist (p / 2) p = p / 2`. -/
theorem half_floor_ge_third (p : Nat) (hp : p ≥ 2) :
    3 * (p / 2) ≥ p ∧ circDist (p / 2) p = p / 2 := by
  constructor
  · omega
  · unfold circDist
    have hlt : p / 2 < p := by omega
    rw [Nat.mod_eq_of_lt hlt]
    have hle : p / 2 ≤ p - p / 2 := by omega
    simp [hle]

/-- Helper: if `3 ∤ v`, the three shifts `r`, `r + p * v`, `r + 2 * p * v` modulo `3 * p`
    hit `[p, 2 * p]` for at least one index `j ∈ {0, 1, 2}`. -/
theorem equilateral_arc_hit_scaled (p r v : Nat) (hp : p ≥ 1) (hv : ¬ (3 ∣ v)) :
    (p ≤ r % (3 * p) ∧ r % (3 * p) ≤ 2 * p) ∨
    (p ≤ (r + p * v) % (3 * p) ∧ (r + p * v) % (3 * p) ≤ 2 * p) ∨
    (p ≤ (r + 2 * p * v) % (3 * p) ∧ (r + 2 * p * v) % (3 * p) ≤ 2 * p) := by
  have hmod3 : v % 3 = 1 ∨ v % 3 = 2 := by
    have hne : v % 3 ≠ 0 := fun h => hv (Nat.dvd_of_mod_eq_zero h)
    have hlt : v % 3 < 3 := Nat.mod_lt v (by omega)
    omega
  have hpv_mod : ∀ k : Nat, (r + k * p * v) % (3 * p) = (r + (k * (v % 3)) * p) % (3 * p) := by
    intro k
    have hv_eq : v = 3 * (v / 3) + v % 3 := (Nat.div_add_mod v 3).symm
    have hrew : r + k * p * v = (r + k * (v % 3) * p) + (k * (v / 3)) * (3 * p) := by
      conv => lhs; rw [hv_eq]
      rw [Nat.mul_add]
      have h1 : k * p * (3 * (v / 3)) = k * (v / 3) * (3 * p) := by
        calc k * p * (3 * (v / 3))
            = (k * p * 3) * (v / 3) := (Nat.mul_assoc (k * p) 3 (v / 3)).symm
          _ = (k * (3 * p)) * (v / 3) := by rw [Nat.mul_assoc k p 3, Nat.mul_comm p 3]
          _ = (k * (v / 3)) * (3 * p) := Nat.mul_right_comm k (3 * p) (v / 3)
      have h2 : k * p * (v % 3) = k * (v % 3) * p := Nat.mul_right_comm k p (v % 3)
      omega
    rw [hrew, Nat.add_mul_mod_self_right]
  have hbase := equilateral_arc_hit p r hp
  rcases hmod3 with h1 | h2
  · have hm1 : (r + p * v) % (3 * p) = (r + p) % (3 * p) := by
      have := hpv_mod 1
      simp [h1] at this
      exact this
    have hm2 : (r + 2 * p * v) % (3 * p) = (r + 2 * p) % (3 * p) := by
      have := hpv_mod 2
      simp [h1] at this
      exact this
    rw [hm1, hm2]
    exact hbase
  · have hm1 : (r + p * v) % (3 * p) = (r + 2 * p) % (3 * p) := by
      have := hpv_mod 1
      simp [h2] at this
      exact this
    have hm2 : (r + 2 * p * v) % (3 * p) = (r + p) % (3 * p) := by
      have := hpv_mod 2
      simp [h2] at this
      have h4 : (r + 4 * p) % (3 * p) = (r + p) % (3 * p) := by
        have : r + 4 * p = (r + p) + 3 * p := by omega
        rw [this, Nat.add_mod_right]
      rw [this, h4]
    rw [hm1, hm2]
    rcases hbase with ha | hb | hc
    · exact Or.inl ha
    · exact Or.inr (Or.inr hb)
    · exact Or.inr (Or.inl hc)

/-- **Theorem 1 (Exact Sufficiency for `3 ∣ v1`, `3 ∤ v2`):**
    Given `p ≥ 2`, `v1 = 3 * w1`, `3 ∤ v2`, and `c` with `c * w1 % p = p / 2`,
    there exists `a ∈ {c, c + p, c + 2 * p}` lonely for BOTH `v1` and `v2` at denominator `3 * p`. -/
theorem q3_exact_sufficiency (p w1 v2 c : Nat) (hp : p ≥ 2)
    (hv2 : ¬ (3 ∣ v2)) (hc : c * w1 % p = p / 2) :
    ∃ a : Nat, (a = c ∨ a = c + p ∨ a = c + 2 * p) ∧
      3 * circDist (a * (3 * w1)) (3 * p) ≥ 3 * p ∧
      3 * circDist (a * v2) (3 * p) ≥ 3 * p := by
  have hv1_ok : ∀ j : Nat, 3 * circDist ((c + j * p) * (3 * w1)) (3 * p) ≥ 3 * p := by
    intro j
    have hrew : (c + j * p) * (3 * w1) = 3 * ((c + j * p) * w1) := by
      rw [Nat.mul_left_comm]
    rw [hrew, circDist_mul_left]
    have hmod : ((c + j * p) * w1) % p = p / 2 := by
      rw [Nat.add_mul, Nat.mul_right_comm j p w1, Nat.add_mul_mod_self_right, hc]
    rw [← circDist_mod, hmod]
    have hhalf := half_floor_ge_third p hp
    rw [hhalf.2]
    omega
  have hv2_ok_of_arc : ∀ a : Nat,
      (p ≤ (a * v2) % (3 * p) ∧ (a * v2) % (3 * p) ≤ 2 * p) →
      3 * circDist (a * v2) (3 * p) ≥ 3 * p := by
    intro a harc
    have hge : circDist (a * v2) (3 * p) ≥ p := by
      rw [circDist_ge_iff (by omega : 3 * p > 0)]
      exact ⟨by omega, by omega⟩
    omega
  have harc := equilateral_arc_hit_scaled p (c * v2) v2 (by omega) hv2
  rcases harc with h0 | h1 | h2
  · refine ⟨c, Or.inl rfl, ?_, hv2_ok_of_arc c h0⟩
    simpa using hv1_ok 0
  · refine ⟨c + p, Or.inr (Or.inl rfl), ?_, ?_⟩
    · simpa using hv1_ok 1
    · apply hv2_ok_of_arc (c + p)
      rwa [Nat.add_mul]
  · refine ⟨c + 2 * p, Or.inr (Or.inr rfl), ?_, ?_⟩
    · simpa using hv1_ok 2
    · apply hv2_ok_of_arc (c + 2 * p)
      rwa [Nat.add_mul]

/-- Constructive Bézout modular solution: whenever `Nat.gcd w m = 1` and `m ≥ 2`,
    for any target `t < m` there exists `c < m` with `c * w % m = t`. -/
theorem exists_mod_mul_eq (w m t : Nat) (hm : m ≥ 2) (hcop : Nat.gcd w m = 1) (ht : t < m) :
    ∃ c : Nat, c < m ∧ (c * w) % m = t := by
  have hbez := extGcd_spec w m
  rw [hcop] at hbez
  let gA := (extGcd w m).1
  let gB := (extGcd w m).2
  have hbez' : (1 : Int) = (w : Int) * gA + (m : Int) * gB := by
    simpa [gA, gB] using hbez
  let x : Int := (gA * (t : Int)) % (m : Int)
  have hm_pos : (m : Int) > 0 := by omega
  have hx_nonneg : 0 ≤ x := Int.emod_nonneg _ (by omega)
  have hx_lt : x < (m : Int) := Int.emod_lt_of_pos _ hm_pos
  let c : Nat := x.toNat
  have hc_int : (c : Int) = x := Int.toNat_of_nonneg hx_nonneg
  have hc_lt : c < m := by omega
  refine ⟨c, hc_lt, ?_⟩
  have hmod_int : ((c : Int) * (w : Int)) % (m : Int) = (t : Int) := by
    have h1 : ((c : Int) * (w : Int)) % (m : Int) =
        (((gA * (t : Int)) % (m : Int)) * (w : Int)) % (m : Int) := by
      rw [hc_int]
    rw [h1, Int.mul_emod, Int.emod_emod, ← Int.mul_emod]
    have h2 : gA * (t : Int) * (w : Int) = (t : Int) * ((w : Int) * gA) := by
      rw [Int.mul_right_comm, Int.mul_comm gA (w : Int), Int.mul_comm]
    rw [h2]
    have h3 : (w : Int) * gA = 1 - (m : Int) * gB := by omega
    rw [h3, Int.mul_sub, Int.mul_one]
    have h4 : (t : Int) - (t : Int) * ((m : Int) * gB) =
        (t : Int) + (m : Int) * (-(t : Int) * gB) := by
      have hA : (t : Int) * ((m : Int) * gB) = (m : Int) * ((t : Int) * gB) := by
        rw [Int.mul_left_comm]
      have hB : (m : Int) * (-(t : Int) * gB) = -((m : Int) * ((t : Int) * gB)) := by
        rw [Int.neg_mul, Int.mul_neg]
      omega
    rw [h4, Int.add_emod, Int.mul_emod_right, Int.add_zero, Int.emod_emod]
    exact Int.emod_eq_of_lt (by omega) (by omega)
  have hcast : (((c * w) % m : Nat) : Int) = ((c : Int) * (w : Int)) % (m : Int) := by
    rw [Int.ofNat_emod, Int.ofNat_mul]
  omega

/-- **Full Theorem 1 (Composite AND Prime `p ≥ 1`, Exact Iff for `q = 3`):**
    For EVERY primitive pair `(v1, v2)` (`Nat.gcd v1 v2 = 1`) and EVERY `p ≥ 1`,
    `∃ a, 1 ≤ a ∧ a < 3 * p ∧ IsLonelySpeed 3 a (3 * p) v1 ∧ IsLonelySpeed 3 a (3 * p) v2`
    if and only if `¬ (3 * p ∣ v1) ∧ ¬ (3 * p ∣ v2)`. -/
theorem q3_complete_iff (p v1 v2 : Nat) (hp : p ≥ 1) (hprim : Nat.gcd v1 v2 = 1) :
    (∃ a : Nat, 1 ≤ a ∧ a < 3 * p ∧
      3 * circDist (a * v1) (3 * p) ≥ 3 * p ∧
      3 * circDist (a * v2) (3 * p) ≥ 3 * p) ↔
    (¬ (3 * p ∣ v1) ∧ ¬ (3 * p ∣ v2)) := by
  constructor
  · rintro ⟨a, _, _, h1, h2⟩
    constructor
    · intro hd1
      have hbad := (q3_necessity p v1 a hp hd1).2
      omega
    · intro hd2
      have hbad := (q3_necessity p v2 a hp hd2).2
      omega
  · rintro ⟨hnd1, hnd2⟩
    have solve_one_mult : ∀ u1 u2 : Nat, 3 ∣ u1 → ¬ (3 ∣ u2) → ¬ (3 * p ∣ u1) →
        ∃ a : Nat, 1 ≤ a ∧ a < 3 * p ∧
          3 * circDist (a * u1) (3 * p) ≥ 3 * p ∧
          3 * circDist (a * u2) (3 * p) ≥ 3 * p := by
      intro u1 u2 h3u1 h3u2 hndu1
      rcases h3u1 with ⟨w1, hw1⟩
      subst hw1
      have hp_ndvd : ¬ (p ∣ w1) := by
        intro hpw
        rcases hpw with ⟨k, hk⟩
        exact hndu1 ⟨k, by rw [hk, Nat.mul_assoc]⟩
      let d := Nat.gcd w1 p
      have hd_pos : d > 0 := Nat.gcd_pos_of_pos_right w1 (by omega)
      have hd_dvd_w1 : d ∣ w1 := Nat.gcd_dvd_left w1 p
      have hd_dvd_p : d ∣ p := Nat.gcd_dvd_right w1 p
      let p' := p / d
      let w1' := w1 / d
      have hp_eq : p = d * p' := (Nat.mul_div_cancel' hd_dvd_p).symm
      have hw1_eq : w1 = d * w1' := (Nat.mul_div_cancel' hd_dvd_w1).symm
      have hp'_ge2 : p' ≥ 2 := by
        cases h : p' with
        | zero => exfalso; rw [h, Nat.mul_zero] at hp_eq; omega
        | succ n =>
          cases n with
          | zero =>
            exfalso
            rw [h, Nat.mul_one] at hp_eq
            exact hp_ndvd (by rw [hp_eq]; exact hd_dvd_w1)
          | succ m => exact Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le m))
      have hcop' : Nat.gcd w1' p' = 1 := by
        have hmul : d * Nat.gcd w1' p' = d := by
          rw [← Nat.gcd_mul_left, ← hw1_eq, ← hp_eq]
        exact Nat.eq_of_mul_eq_mul_left hd_pos (by simpa using hmul)
      have ⟨c, hc_lt, hc_eq⟩ := exists_mod_mul_eq w1' p' (p' / 2) hp'_ge2 hcop' (by omega)
      have hc_pos : c ≥ 1 := by
        rcases Decidable.em (c ≥ 1) with h0 | h0
        · exact h0
        · exfalso
          have hc0 : c = 0 := by omega
          rw [hc0, Nat.zero_mul, Nat.zero_mod] at hc_eq
          omega
      have hc_lt_p : c < p := by
        have : p' ≤ p := by rw [hp_eq]; exact Nat.le_mul_of_pos_left p' hd_pos
        omega
      have hv1_ok : ∀ j : Nat, 3 * circDist ((c + j * p) * (3 * w1)) (3 * p) ≥ 3 * p := by
        intro j
        have h1 : (c + j * p) * (3 * w1) = (3 * d) * ((c + j * d * p') * w1') := by
          conv => lhs; rw [hp_eq, hw1_eq]
          have hA : c + j * (d * p') = c + j * d * p' := by rw [Nat.mul_assoc]
          rw [hA]
          have hB : 3 * (d * w1') = (3 * d) * w1' := by rw [Nat.mul_assoc]
          rw [hB, Nat.mul_left_comm]
        have h2 : 3 * p = (3 * d) * p' := by
          conv => lhs; rw [hp_eq]
          rw [Nat.mul_assoc]
        rw [h1, h2, circDist_mul_left]
        have hmod : ((c + j * d * p') * w1') % p' = p' / 2 := by
          rw [Nat.add_mul, Nat.mul_right_comm (j * d) p' w1', Nat.add_mul_mod_self_right, hc_eq]
        rw [← circDist_mod, hmod]
        have hhalf := half_floor_ge_third p' hp'_ge2
        rw [hhalf.2]
        have h3 : 3 * (p' / 2) ≥ p' := hhalf.1
        have h4 : (3 * d) * p' ≤ (3 * d) * (3 * (p' / 2)) := Nat.mul_le_mul_left (3 * d) h3
        have h5 : (3 * d) * (3 * (p' / 2)) = 3 * ((3 * d) * (p' / 2)) := by
          rw [Nat.mul_left_comm]
        omega
      have hv2_ok_of_arc : ∀ a : Nat,
          (p ≤ (a * u2) % (3 * p) ∧ (a * u2) % (3 * p) ≤ 2 * p) →
          3 * circDist (a * u2) (3 * p) ≥ 3 * p := by
        intro a harc
        have hge : circDist (a * u2) (3 * p) ≥ p := by
          rw [circDist_ge_iff (by omega : 3 * p > 0)]
          exact ⟨by omega, by omega⟩
        omega
      have harc := equilateral_arc_hit_scaled p (c * u2) u2 hp h3u2
      rcases harc with h0 | h1 | h2
      · refine ⟨c, hc_pos, by omega, ?_, hv2_ok_of_arc c h0⟩
        simpa using hv1_ok 0
      · refine ⟨c + p, by omega, by omega, ?_, ?_⟩
        · simpa using hv1_ok 1
        · apply hv2_ok_of_arc (c + p); rwa [Nat.add_mul]
      · refine ⟨c + 2 * p, by omega, by omega, ?_, ?_⟩
        · simpa using hv1_ok 2
        · apply hv2_ok_of_arc (c + 2 * p); rwa [Nat.add_mul]
    rcases Decidable.em (3 ∣ v1) with h3v1 | h3v1
    · have h3v2 : ¬ (3 ∣ v2) := by
        intro h3v2
        have hd3 : 3 ∣ Nat.gcd v1 v2 := Nat.dvd_gcd h3v1 h3v2
        rw [hprim] at hd3
        have := Nat.le_of_dvd (by omega) hd3
        omega
      exact solve_one_mult v1 v2 h3v1 h3v2 hnd1
    · rcases Decidable.em (3 ∣ v2) with h3v2 | h3v2
      · have ⟨a, hlo, hhi, ha2, ha1⟩ := solve_one_mult v2 v1 h3v2 h3v1 hnd2
        exact ⟨a, hlo, hhi, ha1, ha2⟩
      · have ⟨ha1, ha2⟩ := q3_non_mult_three p v1 v2 hp h3v1 h3v2
        exact ⟨p, hp, by omega, ha1, ha2⟩

/-! ## Theorem 2: Universal Non-Multiple Criterion for ALL `q ≥ 3` and ALL `p ≥ 1` -/

/-- **Theorem 2:** For every `q ≥ 3`, every `p ≥ 1`, and every speed `v` with `q ∤ v`,
    the time `t = p / (p * q) = 1 / q` satisfies `‖t * v‖ ≥ 1 / q`. -/
theorem universal_non_multiple_criterion (q p v : Nat) (hq : q ≥ 3) (_hp : p ≥ 1)
    (hndvd : ¬ (q ∣ v)) :
    q * circDist (p * v) (p * q) ≥ p * q := by
  rw [circDist_mul_left]
  have hmod_ne : v % q ≠ 0 := fun h => hndvd (Nat.dvd_of_mod_eq_zero h)
  have hmod_lt : v % q < q := Nat.mod_lt v (by omega)
  have hcd_ge1 : circDist v q ≥ 1 := by
    rw [circDist_ge_iff (by omega : q > 0)]
    exact ⟨by omega, by omega⟩
  have h1 : (q * p) * 1 ≤ (q * p) * circDist v q := Nat.mul_le_mul_left (q * p) hcd_ge1
  rw [Nat.mul_one, Nat.mul_assoc] at h1
  have hqp : q * p = p * q := Nat.mul_comm q p
  omega

/-- Tuple version of Theorem 2: if no speed in `vs` is divisible by `q`, then
    `t = p / (p * q)` is a loneliness time for the entire tuple `vs`. -/
theorem universal_non_multiple_tuple (q p : Nat) (vs : List Nat) (hq : q ≥ 3) (hp : p ≥ 1)
    (hndvd : ∀ v ∈ vs, ¬ (q ∣ v)) :
    IsLonelyTuple q p (p * q) vs := by
  intro v hv
  exact universal_non_multiple_criterion q p v hq hp (hndvd v hv)

/-! ## Theorem 3: Universal Tight / Non-Tight Dichotomy -/

/-- **Theorem 3(a), Width Lower Bound:**
    If `r1 / (q * v1) < r2 / (q * v2)` (equivalently `r1 * v2 < r2 * v1`) and
    `p ≥ Nat.lcm v1 v2`, then `p * (r2 * v1 - r1 * v2) ≥ v1 * v2`,
    which means the scaled interval `[p * q * A, p * q * B]` has length `≥ 1`. -/
theorem endpoint_gap_lower_bound (v1 v2 r1 r2 p : Nat)
    (_hv1 : v1 > 0) (_hv2 : v2 > 0)
    (hlt : r1 * v2 < r2 * v1) (hp : p ≥ Nat.lcm v1 v2) :
    p * (r2 * v1 - r1 * v2) ≥ v1 * v2 := by
  let d := Nat.gcd v1 v2
  have hd_dvd_v1 : d ∣ v1 := Nat.gcd_dvd_left v1 v2
  have hd_dvd_v2 : d ∣ v2 := Nat.gcd_dvd_right v1 v2
  have hd_dvd_diff : d ∣ (r2 * v1 - r1 * v2) := by
    have h1 : d ∣ r2 * v1 := Nat.dvd_trans hd_dvd_v1 (Nat.dvd_mul_left v1 r2)
    have h2 : d ∣ r1 * v2 := Nat.dvd_trans hd_dvd_v2 (Nat.dvd_mul_left v2 r1)
    exact dvd_sub_nat h1 h2
  have hdiff_pos : r2 * v1 - r1 * v2 > 0 := by omega
  have hdiff_ge_d : r2 * v1 - r1 * v2 ≥ d := Nat.le_of_dvd hdiff_pos hd_dvd_diff
  have hmul := Nat.mul_le_mul hp hdiff_ge_d
  have hgl : Nat.lcm v1 v2 * d = v1 * v2 := by
    rw [Nat.mul_comm]
    exact Nat.gcd_mul_lcm v1 v2
  omega

/-- **Theorem 3(a), Constructive Lattice Point in an Interval of Length `≥ 1`:**
    Whenever `numB / denB - numA / denA ≥ 1`, there is a constructive integer witness `a`
    satisfying `numA / denA ≤ a ≤ numB / denB`. -/
theorem interval_contains_integer (numA denA numB denB : Nat)
    (hA : denA > 0) (_hB : denB > 0)
    (hgap : numB * denA ≥ numA * denB + denA * denB) :
    ∃ a : Nat, numA ≤ a * denA ∧ a * denB ≤ numB := by
  have hdm : denA * ((numA + denA - 1) / denA) + (numA + denA - 1) % denA = numA + denA - 1 :=
    Nat.div_add_mod (numA + denA - 1) denA
  have hmlt : (numA + denA - 1) % denA < denA := Nat.mod_lt (numA + denA - 1) hA
  have hcomm : ((numA + denA - 1) / denA) * denA = denA * ((numA + denA - 1) / denA) :=
    Nat.mul_comm _ _
  have hlo : numA ≤ ((numA + denA - 1) / denA) * denA := by omega
  have ha_ub : ((numA + denA - 1) / denA) * denA ≤ numA + denA - 1 := by omega
  have hhi : ((numA + denA - 1) / denA) * denB ≤ numB := by
    have h1 : (((numA + denA - 1) / denA) * denA) * denB ≤ (numA + denA - 1) * denB :=
      Nat.mul_le_mul_right denB ha_ub
    have h2 : (numA + denA - 1) * denB ≤ (numA + denA) * denB :=
      Nat.mul_le_mul_right denB (by omega)
    have h3 : (numA + denA) * denB = numA * denB + denA * denB := Nat.add_mul numA denA denB
    have h4 : (((numA + denA - 1) / denA) * denB) * denA = (((numA + denA - 1) / denA) * denA) * denB :=
      Nat.mul_right_comm _ denB denA
    have h5 : (((numA + denA - 1) / denA) * denB) * denA ≤ numB * denA := by omega
    exact le_of_mul_le_mul_right_nat h5 hA
  exact ⟨(numA + denA - 1) / denA, hlo, hhi⟩

/-- **Theorem 3(a), `q` Consecutive Integers in an Interval of Length `≥ q`:**
    Whenever `numB / denB - numA / denA ≥ q`, there exists `m : Nat` such that all `q`
    consecutive integers `m, m + 1, ..., m + q - 1` lie in `[numA / denA, numB / denB]`. -/
theorem interval_contains_q_consecutive (q numA denA numB denB : Nat)
    (_hq : q ≥ 1) (hA : denA > 0) (_hB : denB > 0)
    (hgap : numB * denA ≥ numA * denB + q * denA * denB) :
    ∃ m : Nat, ∀ k : Nat, k < q → numA ≤ (m + k) * denA ∧ (m + k) * denB ≤ numB := by
  have hdm : denA * ((numA + denA - 1) / denA) + (numA + denA - 1) % denA = numA + denA - 1 :=
    Nat.div_add_mod (numA + denA - 1) denA
  have hmlt : (numA + denA - 1) % denA < denA := Nat.mod_lt (numA + denA - 1) hA
  have hcomm : ((numA + denA - 1) / denA) * denA = denA * ((numA + denA - 1) / denA) :=
    Nat.mul_comm _ _
  have hlo0 : numA ≤ ((numA + denA - 1) / denA) * denA := by omega
  have hm_ub : ((numA + denA - 1) / denA) * denA ≤ numA + denA - 1 := by omega
  refine ⟨(numA + denA - 1) / denA, ?_⟩
  intro k hk
  constructor
  · have hle : ((numA + denA - 1) / denA) * denA ≤ ((numA + denA - 1) / denA + k) * denA :=
      Nat.mul_le_mul_right denA (Nat.le_add_right _ k)
    omega
  · have hk1 : k + 1 ≤ q := by omega
    have hstep : ((numA + denA - 1) / denA + k) * denA ≤ numA + q * denA := by
      rw [Nat.add_mul]
      have hkd : k * denA + denA = (k + 1) * denA := by
        rw [Nat.add_mul, Nat.one_mul]
      have hqle : (k + 1) * denA ≤ q * denA := Nat.mul_le_mul_right denA hk1
      omega
    have h1 : (((numA + denA - 1) / denA + k) * denA) * denB ≤ (numA + q * denA) * denB :=
      Nat.mul_le_mul_right denB hstep
    have h2 : (numA + q * denA) * denB = numA * denB + q * denA * denB := by
      rw [Nat.add_mul]
    have h3 : (((numA + denA - 1) / denA + k) * denB) * denA =
        (((numA + denA - 1) / denA + k) * denA) * denB :=
      Nat.mul_right_comm _ denB denA
    have h4 : (((numA + denA - 1) / denA + k) * denB) * denA ≤ numB * denA := by omega
    exact le_of_mul_le_mul_right_nat h4 hA

/-- **Euler's Totient `φ(q) ≥ 2` Explicit Witness:**
    For every `q ≥ 3` and every `m : Nat`, among the `q` consecutive integers
    `m, m + 1, ..., m + q - 1`, there exist two DISTINCT indices `i, j < q`
    such that `Nat.gcd (m + i) q = 1` and `Nat.gcd (m + j) q = 1`. -/
theorem phi_ge_two_explicit (q m : Nat) (hq : q ≥ 3) :
    ∃ i j : Nat, i < q ∧ j < q ∧ i ≠ j ∧
      Nat.gcd (m + i) q = 1 ∧ Nat.gcd (m + j) q = 1 := by
  let r := m % q
  have hr : r < q := Nat.mod_lt m (by omega)
  let i := (q + 1 - r) % q
  let j := (2 * q - 1 - r) % q
  have hi_lt : i < q := Nat.mod_lt _ (by omega)
  have hj_lt : j < q := Nat.mod_lt _ (by omega)
  have hmi_mod : (m + i) % q = 1 := by
    have h1 : (m + i) % q = (r + (q + 1 - r)) % q := by
      calc (m + i) % q
          = (m % q + i % q) % q := Nat.add_mod m i q
        _ = (r + (q + 1 - r) % q) % q := by rw [Nat.mod_mod]
        _ = (r % q + (q + 1 - r) % q) % q := by rw [Nat.mod_eq_of_lt hr]
        _ = (r + (q + 1 - r)) % q := (Nat.add_mod r (q + 1 - r) q).symm
    rw [h1]
    have h2 : r + (q + 1 - r) = 1 + q := by omega
    rw [h2, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  have hmj_mod : (m + j) % q = q - 1 := by
    have h1 : (m + j) % q = (r + (2 * q - 1 - r)) % q := by
      calc (m + j) % q
          = (m % q + j % q) % q := Nat.add_mod m j q
        _ = (r + (2 * q - 1 - r) % q) % q := by rw [Nat.mod_mod]
        _ = (r % q + (2 * q - 1 - r) % q) % q := by rw [Nat.mod_eq_of_lt hr]
        _ = (r + (2 * q - 1 - r)) % q := (Nat.add_mod r (2 * q - 1 - r) q).symm
    rw [h1]
    have h2 : r + (2 * q - 1 - r) = (q - 1) + q := by omega
    rw [h2, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  have hij : i ≠ j := by
    intro heq
    rw [heq] at hmi_mod
    omega
  have hg_i : Nat.gcd (m + i) q = 1 := by
    rw [Nat.gcd_comm, Nat.gcd_rec, hmi_mod]
    exact Nat.gcd_one_left q
  have hg_j : Nat.gcd (m + j) q = 1 := by
    rw [Nat.gcd_comm, Nat.gcd_rec, hmj_mod, Nat.gcd_comm]
    have hqeq : q = (q - 1) + 1 := by omega
    conv => lhs; arg 1; rw [hqeq]
    rw [gcd_add_self_left_nat, Nat.gcd_one_right]
  exact ⟨i, j, hi_lt, hj_lt, hij, hg_i, hg_j⟩

/-- Helper: if `p` is prime and `p ∤ x`, then `Nat.gcd x p = 1`. -/
theorem gcd_eq_one_of_prime_not_dvd {p x : Nat} (hp : IsPrime p) (hnd : ¬ (p ∣ x)) :
    Nat.gcd x p = 1 := by
  have hdvd : Nat.gcd x p ∣ p := Nat.gcd_dvd_right x p
  rcases hp.2 (Nat.gcd x p) hdvd with h1 | hp_eq
  · exact h1
  · exfalso
    have hpx : p ∣ x := by rw [← hp_eq]; exact Nat.gcd_dvd_left x p
    exact hnd hpx

/-- **Theorem 3(a), Reduced Pigeonhole Lemma:**
    If `p > q ≥ 3` is prime and `i, j < q` are distinct with `gcd(m + i, q) = gcd(m + j, q) = 1`,
    then at least one of `m + i`, `m + j` is coprime to `p * q`. -/
theorem reduced_pigeonhole_coprime (q p m i j : Nat)
    (_hq : q ≥ 3) (hp : IsPrime p) (hpgt : p > q)
    (hi : i < q) (hj : j < q) (hij : i ≠ j)
    (hgi : Nat.gcd (m + i) q = 1) (hgj : Nat.gcd (m + j) q = 1) :
    Nat.gcd (m + i) (p * q) = 1 ∨ Nat.gcd (m + j) (p * q) = 1 := by
  rcases Decidable.em (p ∣ (m + i)) with hpi | hpi
  · right
    have hnpj : ¬ (p ∣ (m + j)) := by
      intro hpj
      rcases Decidable.em (i < j) with hle | hle
      · have hsub : p ∣ ((m + j) - (m + i)) := dvd_sub_nat hpj hpi
        have heq : (m + j) - (m + i) = j - i := by omega
        rw [heq] at hsub
        have hle' := Nat.le_of_dvd (by omega : j - i > 0) hsub
        omega
      · have hsub : p ∣ ((m + i) - (m + j)) := dvd_sub_nat hpi hpj
        have heq : (m + i) - (m + j) = i - j := by omega
        rw [heq] at hsub
        have hle' := Nat.le_of_dvd (by omega : i - j > 0) hsub
        omega
    exact gcd_mul_eq_one (gcd_eq_one_of_prime_not_dvd hp hnpj) hgj
  · left
    exact gcd_mul_eq_one (gcd_eq_one_of_prime_not_dvd hp hpi) hgi

/-- **Corollary of `phi_ge_two_explicit` + `reduced_pigeonhole_coprime`:**
    Any `q` consecutive integers contain an integer coprime to `p * q` whenever `p > q ≥ 3` is prime. -/
theorem consecutive_has_coprime_pq (q p m : Nat) (hq : q ≥ 3) (hp : IsPrime p) (hpgt : p > q) :
    ∃ k : Nat, k < q ∧ Nat.gcd (m + k) (p * q) = 1 := by
  have ⟨i, j, hi, hj, hij, hgi, hgj⟩ := phi_ge_two_explicit q m hq
  rcases reduced_pigeonhole_coprime q p m i j hq hp hpgt hi hj hij hgi hgj with h1 | h2
  · exact ⟨i, hi, h1⟩
  · exact ⟨j, hj, h2⟩

/-- **Theorem 3(b), Strictly Reduced Obstruction for Tight Tuples:**
    A rational `r / D` (`D > 0`) cannot equal a strictly reduced fraction `a / (p * q)`
    (`gcd(a, p * q) = 1`) for any prime `p > D`. -/
theorem tight_reduced_obstruction (q p r D a : Nat)
    (hp : IsPrime p) (hD : D > 0) (hpgt : p > D)
    (heq : r * (p * q) = a * D) (hcop : Nat.gcd a (p * q) = 1) : False := by
  have hp_dvd_lhs : p ∣ r * (p * q) := by
    refine ⟨r * q, ?_⟩
    rw [Nat.mul_left_comm]
  have hp_dvd_rhs : p ∣ a * D := by rwa [← heq]
  have hcop_pD : Nat.gcd p D = 1 := by
    rw [Nat.gcd_comm]
    apply gcd_eq_one_of_prime_not_dvd hp
    intro hdvd
    have := Nat.le_of_dvd hD hdvd
    omega
  have hp_dvd_a : p ∣ a := dvd_of_gcd_one_mul hcop_pD hp_dvd_rhs
  have hp_dvd_pq : p ∣ p * q := Nat.dvd_mul_right p q
  have hp_dvd_gcd : p ∣ Nat.gcd a (p * q) := Nat.dvd_gcd hp_dvd_a hp_dvd_pq
  rw [hcop] at hp_dvd_gcd
  have := Nat.le_of_dvd (by omega) hp_dvd_gcd
  have := hp.1
  omega

/-- **Theorem 3(b), Denominator Collapse for Tight Tuples (Standard Sense):**
    If `D ∣ q * v` and `D ∣ p * q` where `p > v > 0` is prime, then `D ∣ q`. -/
theorem tight_standard_denom_collapse (q p v D : Nat)
    (hp : IsPrime p) (hv : v > 0) (hpgt : p > v)
    (hd1 : D ∣ q * v) (hd2 : D ∣ p * q) : D ∣ q := by
  have hd2' : D ∣ q * p := by rwa [Nat.mul_comm] at hd2
  have hdg : D ∣ Nat.gcd (q * v) (q * p) := Nat.dvd_gcd hd1 hd2'
  rw [Nat.gcd_mul_left] at hdg
  have hcop : Nat.gcd v p = 1 := by
    apply gcd_eq_one_of_prime_not_dvd hp
    intro hdvd
    have := Nat.le_of_dvd hv hdvd
    omega
  rw [hcop, Nat.mul_one] at hdg
  exact hdg

/-- **Theorem 3(b), Standard Obstruction when `q ∣ v`:**
    If `q ∣ v` (`q ≥ 3`), then NO point of `(1/q) * ℤ` is lonely for `v`. -/
theorem tight_standard_obstruction_q_mult (q v b : Nat) (hq : q ≥ 3) (hdvd : q ∣ v) :
    circDist (b * v) q = 0 ∧ q * circDist (b * v) q < q := by
  have hdvd' : q ∣ b * v := Nat.dvd_trans hdvd (Nat.dvd_mul_left v b)
  have h0 : circDist (b * v) q = 0 := circDist_eq_zero_of_dvd hdvd'
  refine ⟨h0, ?_⟩
  rw [h0, Nat.mul_zero]
  omega

/-! ## Theorem 4 (Bonus): Uniqueness of `(1, 2)` as Tight Primitive Pair for `q = 3` -/

/-- **Uniqueness of Tight Pair for `q = 3`:**
    For every primitive pair `1 ≤ v1 < v2` (`gcd(v1, v2) = 1`) other than `(1, 2)`,
    at denominator `N = v1 + v2` there exists `k < N` with STRICT loneliness
    `3 * circDist (k * v1) N > N` and `3 * circDist (k * v2) N > N`. -/
theorem q3_unique_tight_pair (v1 v2 : Nat)
    (hv1 : 1 ≤ v1) (hlt : v1 < v2) (hprim : Nat.gcd v1 v2 = 1)
    (hne : ¬ (v1 = 1 ∧ v2 = 2)) :
    ∃ k : Nat, k < v1 + v2 ∧
      3 * circDist (k * v1) (v1 + v2) > v1 + v2 ∧
      3 * circDist (k * v2) (v1 + v2) > v1 + v2 := by
  let N := v1 + v2
  have hN4 : N ≥ 4 := by
    rcases Decidable.em (v1 = 1) with hv1_eq | hv1_ne
    · have hv2_ne : v2 ≠ 2 := fun hv2_eq => hne ⟨hv1_eq, hv2_eq⟩
      omega
    · omega
  have hcop : Nat.gcd v1 N = 1 := by
    show Nat.gcd v1 (v1 + v2) = 1
    rw [Nat.gcd_comm, gcd_add_self_left_nat]
    exact hprim
  have ⟨k, hk_lt, hk_eq⟩ := exists_mod_mul_eq v1 N (N / 2) (by omega) hcop (by omega)
  have hcd1 : circDist (k * v1) N = N / 2 := by
    rw [← circDist_mod, hk_eq]
    exact (half_floor_ge_third N (by omega)).2
  have hcd2 : circDist (k * v2) N = N / 2 := by
    have hsum : (k * v1 + k * v2) % N = 0 := by
      have : k * v1 + k * v2 = k * N := (Nat.mul_add k v1 v2).symm
      rw [this, Nat.mul_mod_left]
    have hmod2 : (k * v2) % N = N - N / 2 := by
      have h1 : ((k * v1) % N + (k * v2) % N) % N = 0 := by
        rw [← Nat.add_mod]; exact hsum
      rw [hk_eq] at h1
      have hlt2 : (k * v2) % N < N := Nat.mod_lt _ (by omega)
      have hne0 : (k * v2) % N ≠ 0 := by
        intro h0; rw [h0, Nat.add_zero, Nat.mod_eq_of_lt (by omega)] at h1; omega
      rcases Decidable.em (N / 2 + (k * v2) % N ≥ N) with hge | hge
      · have heq : (N / 2 + (k * v2) % N) % N = (N / 2 + (k * v2) % N) - N := by
          have hrew : N / 2 + (k * v2) % N = ((N / 2 + (k * v2) % N) - N) + N := by omega
          conv => lhs; rw [hrew]
          rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        omega
      · rw [Nat.mod_eq_of_lt (by omega)] at h1; omega
    unfold circDist
    rw [hmod2]
    have hdiv_le : N / 2 ≤ N := Nat.div_le_self N 2
    have hsub : N - (N - N / 2) = N / 2 := Nat.sub_sub_self hdiv_le
    rw [hsub]
    rcases Decidable.em (N - N / 2 ≤ N / 2) with h | h
    · simp only [h, ↓reduceIte]
      have h2le : N / 2 + N / 2 ≤ N := by
        have := Nat.div_add_mod N 2
        have hmul : 2 * (N / 2) = N / 2 + N / 2 := Nat.two_mul (N / 2)
        omega
      have hge : N / 2 ≤ N - N / 2 := Nat.le_sub_of_add_le h2le
      exact Nat.le_antisymm h hge
    · simp only [h, ↓reduceIte]
  refine ⟨k, hk_lt, ?_, ?_⟩
  · show 3 * circDist (k * v1) N > N
    rw [hcd1]; omega
  · show 3 * circDist (k * v2) N > N
    rw [hcd2]; omega

/-! ## Theorem 5: Exact Lattice-Point Count & Deterministic Error Bound -/

/-- Exact count of integers `a` in `[N * numA / D, N * numB / D]`. -/
def intervalLatticeCount (N D numA numB : Nat) : Nat :=
  (N * numB) / D + 1 - (N * numA + D - 1) / D

/-- Characterization of integers belonging to the scaled closed rational interval. -/
theorem mem_scaled_interval_iff (N D numA numB a : Nat) (hD : D > 0) :
    (N * numA ≤ a * D ∧ a * D ≤ N * numB) ↔
    ((N * numA + D - 1) / D ≤ a ∧ a ≤ (N * numB) / D) := by
  have hadd_sub : N * numA + D - 1 + 1 = N * numA + D :=
    Nat.sub_add_cancel (Nat.le_trans hD (Nat.le_add_left D (N * numA)))
  constructor
  · rintro ⟨hlo, hhi⟩
    constructor
    · have h1 : N * numA + D - 1 < D * (a + 1) := by
        have hstep : N * numA + D ≤ a * D + D := Nat.add_le_add_right hlo D
        have hmul : a * D + D = D * (a + 1) := by
          rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm D a]
        rw [hmul] at hstep
        exact Nat.lt_of_succ_le (Nat.le_trans (Nat.le_of_eq hadd_sub) hstep)
      have h2 : (N * numA + D - 1) / D < a + 1 := div_lt_of_lt_mul_nat hD h1
      exact Nat.le_of_lt_succ h2
    · exact (Nat.le_div_iff_mul_le hD).mpr hhi
  · rintro ⟨hlo, hhi⟩
    constructor
    · have hdm := Nat.div_add_mod (N * numA + D - 1) D
      have hmlt := Nat.mod_lt (N * numA + D - 1) hD
      have hmul : ((N * numA + D - 1) / D) * D ≤ a * D := Nat.mul_le_mul_right D hlo
      have hcomm : ((N * numA + D - 1) / D) * D = D * ((N * numA + D - 1) / D) := Nat.mul_comm _ _
      rw [hcomm] at hmul
      have hsum : N * numA + D ≤ a * D + D := by
        have hmod_le : (N * numA + D - 1) % D + 1 ≤ D := hmlt
        calc N * numA + D
            = (N * numA + D - 1) + 1 := hadd_sub.symm
          _ = D * ((N * numA + D - 1) / D) + ((N * numA + D - 1) % D + 1) := by
              rw [← Nat.add_assoc, hdm]
          _ ≤ a * D + D := Nat.add_le_add hmul hmod_le
      exact Nat.le_of_add_le_add_right hsum
    · exact (Nat.le_div_iff_mul_le hD).mp hhi

/-- **Theorem 5 (Single-Interval Lattice-Point Error Bound):**
    For any closed interval `[numA / D, numB / D]` (`numA ≤ numB`, `D > 0`) and scale `N ≥ 1`,
    `|intervalLatticeCount N D numA numB - N * (numB - numA) / D| ≤ 1`
    in exact cleared integer arithmetic:
    `-(D : Int) ≤ count * D - N * (numB - numA) ≤ D`. -/
theorem interval_lattice_count_bound (N D numA numB : Nat) (hD : D > 0) (hle : numA ≤ numB) :
    -(D : Int) ≤ (intervalLatticeCount N D numA numB : Int) * (D : Int) -
                  (N : Int) * ((numB : Int) - (numA : Int)) ∧
    (intervalLatticeCount N D numA numB : Int) * (D : Int) -
                  (N : Int) * ((numB : Int) - (numA : Int)) ≤ (D : Int) := by
  unfold intervalLatticeCount
  have hmul_le : N * numA ≤ N * numB := Nat.mul_le_mul_left N hle
  have hadd_sub : N * numA + D - 1 + 1 = N * numA + D :=
    Nat.sub_add_cancel (Nat.le_trans hD (Nat.le_add_left D (N * numA)))
  have hdmB : D * ((N * numB) / D) + (N * numB) % D = N * numB :=
    Nat.div_add_mod (N * numB) D
  have hmltB : (N * numB) % D < D := Nat.mod_lt (N * numB) hD
  have hdmA : D * ((N * numA + D - 1) / D) + (N * numA + D - 1) % D = N * numA + D - 1 :=
    Nat.div_add_mod (N * numA + D - 1) D
  have hmltA : (N * numA + D - 1) % D < D := Nat.mod_lt (N * numA + D - 1) hD
  have hqle : (N * numA + D - 1) / D ≤ (N * numB) / D + 1 := by
    have hlt : D * ((N * numA + D - 1) / D) < D * ((N * numB) / D + 2) := by
      have h1 : D * ((N * numA + D - 1) / D) ≤ N * numA + D - 1 :=
        Nat.le_trans (Nat.le_add_right _ _) (Nat.le_of_eq hdmA)
      have h2 : N * numA + D - 1 < N * numA + D :=
        Nat.lt_of_succ_le (Nat.le_of_eq hadd_sub)
      have h3 : N * numA + D ≤ N * numB + D := Nat.add_le_add_right hmul_le D
      have h4 : N * numB + D < D * ((N * numB) / D) + D + D := by
        have : N * numB < D * ((N * numB) / D) + D := by
          calc N * numB
              = D * ((N * numB) / D) + (N * numB) % D := hdmB.symm
            _ < D * ((N * numB) / D) + D := Nat.add_lt_add_left hmltB _
        exact Nat.add_lt_add_right this D
      have h5 : D * ((N * numB) / D) + D + D = D * ((N * numB) / D + 2) := by
        rw [Nat.mul_add, Nat.mul_two, Nat.add_assoc]
      exact Nat.lt_of_le_of_lt h1 (Nat.lt_trans h2 (Nat.lt_of_le_of_lt h3 (by rwa [h5] at h4)))
    exact Nat.le_of_lt_succ (lt_of_mul_lt_mul_left_nat hlt)
  have hcast : (((N * numB) / D + 1 - (N * numA + D - 1) / D : Nat) : Int) =
      (((N * numB) / D : Nat) : Int) + 1 - (((N * numA + D - 1) / D : Nat) : Int) := by
    rw [Int.ofNat_sub hqle, Int.ofNat_add]
    rfl
  rw [hcast]
  have hexp : ((((N * numB) / D : Nat) : Int) + 1 - (((N * numA + D - 1) / D : Nat) : Int)) * (D : Int) =
      (D : Int) * (((N * numB) / D : Nat) : Int) + (D : Int) - (D : Int) * (((N * numA + D - 1) / D : Nat) : Int) := by
    rw [Int.sub_mul, Int.add_mul, Int.one_mul,
        Int.mul_comm (((N * numB) / D : Nat) : Int), Int.mul_comm (((N * numA + D - 1) / D : Nat) : Int)]
  have hexpN : (N : Int) * ((numB : Int) - (numA : Int)) =
      ((N * numB : Nat) : Int) - ((N * numA : Nat) : Int) := by
    rw [Int.mul_sub, Int.ofNat_mul, Int.ofNat_mul]
  rw [hexp, hexpN]
  have hB1 : (D : Int) * (((N * numB) / D : Nat) : Int) ≤ ((N * numB : Nat) : Int) := by
    have : D * ((N * numB) / D) ≤ N * numB :=
      Nat.le_trans (Nat.le_add_right _ _) (Nat.le_of_eq hdmB)
    exact_mod_cast this
  have hB2 : ((N * numB : Nat) : Int) < (D : Int) * (((N * numB) / D : Nat) : Int) + (D : Int) := by
    have : N * numB < D * ((N * numB) / D) + D := by
      calc N * numB
          = D * ((N * numB) / D) + (N * numB) % D := hdmB.symm
        _ < D * ((N * numB) / D) + D := Nat.add_lt_add_left hmltB _
    exact_mod_cast this
  have hA1 : ((N * numA : Nat) : Int) ≤ (D : Int) * (((N * numA + D - 1) / D : Nat) : Int) := by
    have hsum : N * numA + D ≤ D * ((N * numA + D - 1) / D) + D := by
      calc N * numA + D
          = (N * numA + D - 1) + 1 := hadd_sub.symm
        _ = D * ((N * numA + D - 1) / D) + ((N * numA + D - 1) % D + 1) := by
            rw [← Nat.add_assoc, hdmA]
        _ ≤ D * ((N * numA + D - 1) / D) + D := Nat.add_le_add_left hmltA _
    have : N * numA ≤ D * ((N * numA + D - 1) / D) := Nat.le_of_add_le_add_right hsum
    exact_mod_cast this
  have hA2 : (D : Int) * (((N * numA + D - 1) / D : Nat) : Int) < ((N * numA : Nat) : Int) + (D : Int) := by
    have h1 : D * ((N * numA + D - 1) / D) ≤ N * numA + D - 1 :=
      Nat.le_trans (Nat.le_add_right _ _) (Nat.le_of_eq hdmA)
    have h2 : N * numA + D - 1 < N * numA + D := Nat.lt_of_succ_le (Nat.le_of_eq hadd_sub)
    have : D * ((N * numA + D - 1) / D) < N * numA + D := Nat.lt_of_le_of_lt h1 h2
    exact_mod_cast this
  exact ⟨by omega, by omega⟩

/-- Total lattice-point count across a list of closed rational intervals of common denominator `D`. -/
def multiIntervalCount (N D : Nat) : List (Nat × Nat) → Nat
  | [] => 0
  | (a, b) :: rest => intervalLatticeCount N D a b + multiIntervalCount N D rest

/-- Total scaled numerator length `∑ (b - a)` across a list of intervals. -/
def multiIntervalLen : List (Nat × Nat) → Nat
  | [] => 0
  | (a, b) :: rest => (b - a) + multiIntervalLen rest

/-- **Theorem 5 (Multi-Interval Error Bound for `M` Disjoint Closed Intervals):**
    For any list `ivs` of `M = ivs.length` closed intervals `[a / D, b / D]` (`a ≤ b`),
    `-(M * D) ≤ multiIntervalCount * D - N * multiIntervalLen ≤ M * D`. -/
theorem multi_interval_lattice_count_bound (N D : Nat) (hD : D > 0)
    (ivs : List (Nat × Nat)) (hvalid : ∀ iv ∈ ivs, iv.1 ≤ iv.2) :
    -((ivs.length : Int) * (D : Int)) ≤
      (multiIntervalCount N D ivs : Int) * (D : Int) - (N : Int) * (multiIntervalLen ivs : Int) ∧
    (multiIntervalCount N D ivs : Int) * (D : Int) - (N : Int) * (multiIntervalLen ivs : Int) ≤
      (ivs.length : Int) * (D : Int) := by
  induction ivs with
  | nil =>
    simp [multiIntervalCount, multiIntervalLen]
  | cons hd tl ih =>
    rcases hd with ⟨a, b⟩
    have hab : a ≤ b := hvalid (a, b) (by simp)
    have htl : ∀ iv ∈ tl, iv.1 ≤ iv.2 := fun iv h => hvalid iv (by simp [h])
    have ⟨hlo1, hhi1⟩ := interval_lattice_count_bound N D a b hD hab
    have ⟨hlo2, hhi2⟩ := ih htl
    simp only [multiIntervalCount, multiIntervalLen, List.length_cons]
    have hcast_ba : ((b - a : Nat) : Int) = (b : Int) - (a : Int) := by omega
    have h1 : ((intervalLatticeCount N D a b + multiIntervalCount N D tl : Nat) : Int) * (D : Int) =
        (intervalLatticeCount N D a b : Int) * (D : Int) + (multiIntervalCount N D tl : Int) * (D : Int) := by
      rw [Int.ofNat_add, Int.add_mul]
    have h2 : (N : Int) * (((b - a) + multiIntervalLen tl : Nat) : Int) =
        (N : Int) * ((b : Int) - (a : Int)) + (N : Int) * (multiIntervalLen tl : Int) := by
      rw [Int.ofNat_add, hcast_ba, Int.mul_add]
    have h3 : ((tl.length + 1 : Nat) : Int) * (D : Int) =
        (tl.length : Int) * (D : Int) + (D : Int) := by
      rw [Int.ofNat_add, Int.add_mul]
      simp
    rw [h1, h2, h3]
    exact ⟨by omega, by omega⟩

/-! ## Concrete Kernel-Verified Tight & Obstruction Certificates -/

/-- Tight tuple `v = (1, 2)` at `q = 3` is lonely at `t = 1/3`. -/
theorem q3_tight_12_verified :
    IsLonelyTuple 3 1 3 [1, 2] := by
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl <;> (unfold IsLonelySpeed circDist; decide)

/-- Tight tuple `v = (1, 2, 3)` at `q = 4` is lonely at `t = 1/4`. -/
theorem q4_tight_123_verified :
    IsLonelyTuple 4 1 4 [1, 2, 3] := by
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl | rfl <;> (unfold IsLonelySpeed circDist; decide)

/-- Sporadic tight tuple `v = (1, 3, 4, 7)` at `q = 5` is lonely at `t = 1/5`. -/
theorem q5_tight_1347_verified :
    IsLonelyTuple 5 1 5 [1, 3, 4, 7] := by
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl | rfl | rfl <;> (unfold IsLonelySpeed circDist; decide)

/-- Sporadic tight tuple `v = (1, 3, 4, 5, 9)` at `q = 6` is lonely at `t = 1/6`. -/
theorem q6_tight_13459_verified :
    IsLonelyTuple 6 1 6 [1, 3, 4, 5, 9] := by
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl | rfl | rfl | rfl <;> (unfold IsLonelySpeed circDist; decide)

/-- Non-divisibility `p*q ∤ v_i` does NOT suffice for `q = 4`:
    `v = (1, 3, 4)` at `q = 4, p = 5` (`p * q = 20`) has NO loneliness time `a / 20`. -/
theorem q4_134_fails_p5_verified :
    ∀ a : Nat, a < 20 → ¬ IsLonelyTuple 4 a 20 [1, 3, 4] := by
  have hdec : ∀ a : Fin 20, ¬ (4 * circDist (a.1 * 1) 20 ≥ 20 ∧
      4 * circDist (a.1 * 3) 20 ≥ 20 ∧ 4 * circDist (a.1 * 4) 20 ≥ 20) := by
    decide
  intro a ha hlon
  exact hdec ⟨a, ha⟩ ⟨hlon 1 (by simp), hlon 3 (by simp), hlon 4 (by simp)⟩

end LonelyRunnerPQ
