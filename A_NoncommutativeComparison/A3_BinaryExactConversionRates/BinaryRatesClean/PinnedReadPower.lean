import AnchorResult

noncomputable section
namespace PinnedRates
open AnchorRates Filter Real
open scoped NNReal
set_option maxHeartbeats 1700000

variable {B : Type*} [CommSemiring B] [Algebra ℝ≥0 B]
    {μ : B →+* ℝ} {R : B → B → Prop} {u : ℝ → B} {x y : B}

def singlePairs (μ : B →+* ℝ) (R : B → B → Prop) (u : ℝ → B) (x y : B) :
    Set (ℝ × ℝ) :=
  {z | (∃ σ : B →+* ℝ, (∀ a, 0 ≤ σ a) ∧
      (∀ (c : ℝ≥0) (a : B), σ (c • a) = (c : ℝ) * σ a) ∧
      ((1 < σ (u 1) ∧ ∀ a b, R a b → σ a ≤ σ b) ∨
       (σ (u 1) < 1 ∧ ∀ a b, R a b → σ b ≤ σ a)) ∧
      z = (log (σ x) / log (σ (u 1)), log (σ y) / log (σ (u 1)))) ∨
    (∃ D : B →+ ℝ, D (u 1) = 1 ∧
      (∀ (c : ℝ≥0) (a : B), D (c • a) = (c : ℝ) * D a) ∧
      (∀ a b, D (a*b) = μ a * D b + D a * μ b) ∧
      (∀ a b, R a b → D a ≤ D b) ∧ z = (D x, D y))}

omit [Algebra ℝ≥0 B] in
theorem single_deriv (D : B →+ ℝ)
    (hd : ∀ a b, D (a*b) = μ a * D b + D a * μ b) (nx : μ x = 1) (n : ℕ) :
    D (x^n) = n * D x := by
  induction n with
  | zero =>
    have f := hd 1 1
    rw [one_mul, map_one μ, one_mul, mul_one] at f
    rw [pow_zero, Nat.cast_zero, zero_mul]
    linarith only [f]
  | succ n ih =>
    rw [pow_succ, hd, map_pow μ, nx, one_pow, ih, Nat.cast_succ]
    ring

theorem single_power (R : B → B → Prop) (u : ℝ → B) (nx : μ x = 1) (ny : μ y = 1)
    (a b : ℕ) :
    sourceSlopes μ R u (x^a) (y^b) =
      (fun z : ℝ × ℝ => (a : ℝ) * z.1 - b * z.2) '' singlePairs μ R u x y := by
  ext t
  constructor
  · rintro (⟨σ, p, sc, g, rfl⟩ | ⟨D, d, sc, rule, g, rfl⟩)
    · refine ⟨_, Or.inl ⟨σ, p, sc, g, rfl⟩, ?_⟩
      simp only [map_pow, log_pow, sub_div, mul_div_assoc]
    · refine ⟨_, Or.inr ⟨D, d, sc, rule, g, rfl⟩, ?_⟩
      rw [single_deriv D rule nx a, single_deriv D rule ny b]
  · rintro ⟨z, h, rfl⟩
    rcases h with ⟨σ, p, sc, g, rfl⟩ | ⟨D, d, sc, rule, g, rfl⟩
    · refine Or.inl ⟨σ, p, sc, g, ?_⟩
      simp only [map_pow, log_pow, sub_div, mul_div_assoc]
    · refine Or.inr ⟨D, d, sc, rule, g, ?_⟩
      rw [single_deriv D rule nx a, single_deriv D rule ny b]

theorem single_power_iff (R : B → B → Prop) (u : ℝ → B) (nx : μ x = 1) (ny : μ y = 1)
    (a b : ℕ) :
    0 ∈ upperBounds (sourceSlopes μ R u (x^a) (y^b)) ↔
      ∀ z ∈ singlePairs μ R u x y, (a : ℝ) * z.1 ≤ b * z.2 := by
  rw [single_power R u nx ny a b]
  constructor
  · exact fun h z hz => sub_nonpos.mp (h (Set.mem_image_of_mem _ hz))
  · rintro h _ ⟨z, hz, rfl⟩
    exact sub_nonpos.mpr (h z hz)

theorem single_blocks {r₀ : ℝ} (nx : μ x = 1) (ny : μ y = 1)
    (test : ∀ z ∈ singlePairs μ R u x y, z.1 ≤ r₀ * z.2 ∧ z.2 ≤ 0)
    {a b : ℕ} (le : (b : ℝ) ≤ r₀ * a) :
    0 ∈ upperBounds (sourceSlopes μ R u (x^a) (y^b)) := by
  apply (single_power_iff R u nx ny a b).mpr
  intro z hz
  obtain ⟨p, q⟩ := test z hz
  calc
    (a : ℝ) * z.1 ≤ a * (r₀ * z.2) := mul_le_mul_of_nonneg_left p (Nat.cast_nonneg _)
    _ = r₀ * a * z.2 := by ring
    _ ≤ b * z.2 := mul_le_mul_of_nonpos_right le q

theorem single_nonpos (h : AnchorSystem μ R u) (ny : μ y = 1) (drop : R y 1) :
    ∀ z ∈ singlePairs μ R u x y, z.2 ≤ 0 := by
  intro z hz
  have ht : 0 ∈ sourcePowers R u y 1 1 := by
    change R (y^1) (u 0 * (1:B)^1)
    rwa [pow_one, pow_one, h.ord.zero, one_mul]
  have hz' : z.2 ∈ sourceSlopes μ R u y 1 := by
    rcases hz with ⟨σ, p, sc, g, rfl⟩ | ⟨D, d, sc, rule, g, rfl⟩
    · refine Or.inl ⟨σ, p, sc, g, ?_⟩
      rw [map_one σ, log_one, sub_zero]
    · refine Or.inr ⟨D, d, sc, rule, g, ?_⟩
      have hd := single_deriv D rule ny 0
      rw [pow_zero, Nat.cast_zero, zero_mul] at hd
      rw [hd, sub_zero]
  simpa only [Nat.cast_one, one_mul] using source_lower h ny (map_one μ) ht hz'

theorem single_rational {r r₀ : ℝ} (hr : 0 ≤ r) (lt : r < r₀) :
    ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ r * a < b ∧ (b : ℝ) < r₀ * a := by
  have gap := sub_pos.mpr lt
  obtain ⟨a, ha⟩ := exists_nat_gt (1 / (r₀ - r))
  have ap : 0 < a := Nat.cast_pos.mp ((one_div_pos.mpr gap).trans ha)
  let b := ⌊r*a⌋₊ + 1
  have low : r * a < b := by
    rw [show b = ⌊r*a⌋₊ + 1 from rfl, Nat.cast_add, Nat.cast_one]
    exact Nat.lt_floor_add_one _
  have high : (b : ℝ) < r₀ * a := by
    rw [show b = ⌊r*a⌋₊ + 1 from rfl, Nat.cast_add, Nat.cast_one]
    linarith [(div_lt_iff₀ gap).mp ha, Nat.floor_le (mul_nonneg hr (Nat.cast_nonneg a))]
  exact ⟨a, b, ap, Nat.succ_pos _, low, high⟩

theorem single_strict (h : AnchorSystem μ R u) (nx : μ x = 1) (ny : μ y = 1)
    {r r₀ : ℝ} (hr : 0 ≤ r) (lt : r < r₀)
    (test : ∀ z ∈ singlePairs μ R u x y, z.1 ≤ r₀ * z.2 ∧ z.2 ≤ 0) :
    ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ r * a < b ∧ (b : ℝ) < r₀ * a ∧
      ∀ η : ℝ, 0 < η → ∀ᶠ n : ℕ in atTop, R (x^(a*n)) (u (n*η) * y^(b*n)) := by
  obtain ⟨a, b, ap, bp, low, high⟩ := single_rational hr lt
  refine ⟨a, b, ap, bp, low, high, fun η hp => ?_⟩
  have px : μ (x^a) = 1 := by rw [map_pow, nx, one_pow]
  have py : μ (y^b) = 1 := by rw [map_pow, ny, one_pow]
  have p := (test_iff_tail h px py).mp (single_blocks nx ny test high.le) η hp
  filter_upwards [p] with n hn
  rwa [pow_mul, pow_mul]

end PinnedRates

#print axioms PinnedRates.singlePairs
#print axioms PinnedRates.single_deriv
#print axioms PinnedRates.single_power
#print axioms PinnedRates.single_power_iff
#print axioms PinnedRates.single_blocks
#print axioms PinnedRates.single_nonpos
#print axioms PinnedRates.single_rational
#print axioms PinnedRates.single_strict
