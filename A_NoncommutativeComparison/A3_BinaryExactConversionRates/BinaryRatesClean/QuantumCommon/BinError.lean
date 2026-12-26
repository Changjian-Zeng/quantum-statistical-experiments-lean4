import QuantumCommon.BinBase

/-! A single geometric approximation for every point of the integer window. -/
noncomputable section
namespace QuantumCommon
set_option maxHeartbeats 900000

def binRatio (H : ℕ → ℝ) (j : ℕ) : ℝ := H (j+1) / H j

theorem binRatio_step {N : ℕ} {H : ℕ → ℝ} (hb : BinBounds N H) (j : ℕ) :
    (1 - 6 / ((N:ℝ)+1))^2 * binRatio H j ≤ binRatio H (j+1) ∧
    binRatio H (j+1) ≤ binRatio H j := by
  unfold binRatio
  rw [← mul_div_assoc, div_le_div_iff₀ (hb.pos j) (hb.pos (j+1)),
    div_le_div_iff₀ (hb.pos (j+1)) (hb.pos j)]
  constructor
  · linarith only [hb.lower j]
  · linarith only [hb.upper j]

theorem binRatio_error {N : ℕ} {H : ℕ → ℝ} (hb : BinBounds N H) (j : ℕ) :
    0 ≤ binRatio H 0 - binRatio H j ∧
    binRatio H 0 - binRatio H j ≤ 2 * (6 / ((N:ℝ)+1)) * j * binRatio H 0 := by
  let E : ℝ := 6 / ((N:ℝ)+1)
  have hE : 0 ≤ E := by unfold E; positivity
  induction j with
  | zero => simp
  | succ j ih =>
    obtain ⟨hl, hu⟩ := binRatio_step hb j
    have hp : 0 ≤ binRatio H j := (div_pos (hb.pos _) (hb.pos _)).le
    have h₁ := mul_nonneg (sq_nonneg E) hp
    have h₂ := mul_nonneg hE ih.1
    change (1 - E)^2 * _ ≤ _ at hl
    have h₃ : binRatio H 0 - binRatio H j ≤ 2 * E * j * binRatio H 0 := ih.2
    constructor
    · linarith only [hu, ih.1]
    · change _ ≤ 2 * E * _ * _
      rw [Nat.cast_succ]
      linarith only [h₃, hl, h₁, h₂]

/-- The accumulated curvature loss is at most E times the second falling factorial. -/
theorem binSlope_error {N : ℕ} {H : ℕ → ℝ} (hb : BinBounds N H) (j : ℕ) :
    0 ≤ (binRatio H 0)^j - H j / H 0 ∧
    (binRatio H 0)^j - H j / H 0 ≤
      (6 / ((N:ℝ)+1)) * j * ((j:ℝ)-1) * (binRatio H 0)^j := by
  let E : ℝ := 6 / ((N:ℝ)+1)
  let z := binRatio H 0
  have hz : 0 < z := div_pos (hb.pos _) (hb.pos _)
  have hE : 0 ≤ E := by unfold E; positivity
  change 0 ≤ z^j - H j / H 0 ∧ z^j - H j / H 0 ≤ E * j * ((j:ℝ)-1) * z^j
  induction j with
  | zero => simp [div_self (hb.pos 0).ne']
  | succ j ih =>
    have hs : H (j+1) / H 0 = (H j / H 0) * binRatio H j := by
      unfold binRatio
      field_simp [(hb.pos j).ne', (hb.pos 0).ne']
    have hp := (div_pos (hb.pos j) (hb.pos 0)).le
    have hr : 0 ≤ z - binRatio H j ∧ z - binRatio H j ≤ 2 * E * j * z :=
      binRatio_error hb j
    rw [pow_succ, hs, Nat.cast_succ]
    constructor
    · linarith only [mul_nonneg ih.1 hz.le, mul_nonneg hp hr.1]
    · have h₁ := mul_le_mul_of_nonneg_right ih.2 hz.le
      have h₂ := mul_le_mul (sub_nonneg.mp ih.1) hr.2 hr.1 (pow_nonneg hz.le j)
      linarith only [h₁, h₂]

def binResidual (F : ℕ → ℝ) (k : ℕ) : ℝ :=
  binSum (binRatio (binH F) 0) k - F k / binH F 0

def binDeviation (N k : ℕ) : ℝ :=
  2 / ((N:ℝ)+1) * k * ((k:ℝ)-1) * ((k:ℝ)-2)

theorem binDeviation_step (N j : ℕ) :
    binDeviation N (j+1) - binDeviation N j =
      (6 / ((N:ℝ)+1)) * j * ((j:ℝ)-1) := by
  unfold binDeviation
  push_cast
  ring

theorem binDeviation_mono (N : ℕ) : Monotone (binDeviation N) := by
  apply monotone_nat_of_le_succ
  intro j
  rw [← sub_nonneg, binDeviation_step]
  cases j with
  | zero => simp
  | succ j =>
    rw [Nat.cast_succ, add_sub_cancel_right]
    positivity

theorem binDeviation_nonneg (N k : ℕ) : 0 ≤ binDeviation N k := by
  simpa [binDeviation] using binDeviation_mono N (Nat.zero_le k)

theorem binResidual_step (F : ℕ → ℝ) (j : ℕ) :
    binResidual F (j+1) - binResidual F j =
      (binRatio (binH F) 0)^j - binH F j / binH F 0 := by
  unfold binResidual binSum
  rw [Finset.sum_range_succ, show binH F j = F (j+1) - F j from rfl]
  ring

/-- On an interval with geometric weights bounded by M, sum the slope losses. -/
theorem binResidual_interval {N : ℕ} {F : ℕ → ℝ} (hb : BinBounds N (binH F))
    {a b : ℕ} (hab : a ≤ b) {M : ℝ}
    (hm : ∀ j, a ≤ j → j < b → (binRatio (binH F) 0)^j ≤ M) :
    0 ≤ binResidual F b - binResidual F a ∧
    binResidual F b - binResidual F a ≤ (binDeviation N b - binDeviation N a) * M := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ b hab ih =>
    obtain ⟨h₁,h₂⟩ := ih (fun j hj h => hm j hj (Nat.lt_succ_of_lt h))
    obtain ⟨h₃,h₄⟩ := binSlope_error hb b
    rw [← binResidual_step F b] at h₃ h₄
    rw [← binDeviation_step] at h₄
    have h₅ := mul_le_mul_of_nonneg_left (hm b hab (Nat.lt_succ_self _))
      (sub_nonneg.mpr (binDeviation_mono N (Nat.le_succ b)))
    constructor
    · linarith only [h₁,h₃]
    · linarith only [h₂,h₄,h₅]

/-- The common origin is 0 for increasing powers and K for decreasing powers.
The choice depends on the slopes, never on the evaluation point k. -/
theorem binError_sharp (K : ℕ) {N : ℕ} (F : ℕ → ℝ) (hb : BinBounds N (binH F)) :
    let z := binRatio (binH F) 0
    1/2 ≤ z ∧ z ≤ 2 ∧ ∃ c : ℝ, ∀ k ≤ K,
      |F k / binH F 0 - c - binSum z k| ≤ binDeviation N K * z^k := by
  let z := binRatio (binH F) 0
  have hlo : 1/2 ≤ z := by
    apply (le_div_iff₀ (hb.pos 0)).mpr
    linarith only [hb.lo 0]
  have hhi : z ≤ 2 := (div_le_iff₀ (hb.pos 0)).mpr (hb.hi 0)
  have hz : 0 ≤ z := by linarith only [hlo]
  refine ⟨hlo, hhi, ?_⟩
  rcases le_total 1 z with h | h
  · refine ⟨-binResidual F 0, ?_⟩
    intro k hk
    obtain ⟨ha, hb'⟩ := binResidual_interval hb (Nat.zero_le k) (M := z^k)
      (fun _ _ hj => pow_le_pow_right₀ h hj.le)
    have he : F k / binH F 0 - -binResidual F 0 - binSum z k =
        -(binResidual F k - binResidual F 0) := by
      unfold binResidual z
      ring
    change |F k / binH F 0 - -binResidual F 0 - binSum z k| ≤ binDeviation N K * z^k
    rw [he, abs_neg, abs_of_nonneg ha]
    exact hb'.trans (mul_le_mul_of_nonneg_right
      ((sub_le_self _ (binDeviation_nonneg N 0)).trans (binDeviation_mono N hk)) (pow_nonneg hz k))
  · refine ⟨-binResidual F K, ?_⟩
    intro k hk
    obtain ⟨ha, hb'⟩ := binResidual_interval hb hk (M := z^k)
      (fun _ hj _ => pow_le_pow_of_le_one hz h hj)
    have he : F k / binH F 0 - -binResidual F K - binSum z k =
        binResidual F K - binResidual F k := by
      unfold binResidual z
      ring
    change |F k / binH F 0 - -binResidual F K - binSum z k| ≤ binDeviation N K * z^k
    rw [he, abs_of_nonneg ha]
    exact hb'.trans (mul_le_mul_of_nonneg_right
      (sub_le_self _ (binDeviation_nonneg N k)) (pow_nonneg hz k))

theorem binDeviation_small (K N : ℕ) (hK : 1 ≤ K) (hN : 8*K^3 ≤ N) :
    binDeviation N K ≤ 1/4 := by
  have h : (1:ℝ) ≤ K := by exact_mod_cast hK
  have h' : 8*(K:ℝ)^3 ≤ N := by exact_mod_cast hN
  have hn : (0:ℝ) < N+1 := by positivity
  unfold binDeviation
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_iff₀ hn]
  linarith only [h', h, mul_nonneg (Nat.cast_nonneg (α := ℝ) K) (sub_nonneg.mpr h)]

theorem binError (K N : ℕ) (hK : 1 ≤ K) (hN : 8*K^3 ≤ N)
    (F : ℕ → ℝ) (hb : BinBounds N (binH F)) :
    ∃ z : ℝ, 1/2 ≤ z ∧ z ≤ 2 ∧ ∃ c : ℝ, ∀ k ≤ K,
      |F k / binH F 0 - c - binSum z k| ≤ (1/4:ℝ) * z^k := by
  obtain ⟨hl,hu,c,hc⟩ := binError_sharp K F hb
  refine ⟨binRatio (binH F) 0, hl, hu, c, ?_⟩
  intro k hk
  exact (hc k hk).trans (mul_le_mul_of_nonneg_right
    (binDeviation_small K N hK hN)
    (pow_nonneg (le_trans (by norm_num) hl) k))

end QuantumCommon
