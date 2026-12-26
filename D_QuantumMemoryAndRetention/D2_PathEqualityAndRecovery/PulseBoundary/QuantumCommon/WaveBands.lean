import QuantumCommon.Core

/-! Spectral projections on half-open intervals and lower half-lines. -/
noncomputable section
namespace QuantumCommon
open Matrix
open scoped ComplexOrder MatrixOrder

variable {F T : Type} [Fintype F] [DecidableEq F] [Fintype T]

def waveBand (W : Matrix F F ℂ) (E : F → ℝ) (a b : ℝ) : Matrix F F ℂ :=
  W * diagonal (fun i => if a < E i ∧ E i ≤ b then 1 else 0) * Wᴴ

def waveBelow (W : Matrix F F ℂ) (E : F → ℝ) (b : ℝ) : Matrix F F ℂ :=
  W * diagonal (fun i => if E i ≤ b then 1 else 0) * Wᴴ

private theorem wave_product (W : Matrix F F ℂ) (hu : Wᴴ * W = 1) (f g : F → ℂ) :
    W * diagonal f * Wᴴ * (W * diagonal g * Wᴴ) =
      W * diagonal (fun i => f i * g i) * Wᴴ := by
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_assoc _ Wᴴ W, hu,
    Matrix.mul_one, Matrix.mul_assoc W (diagonal f), diagonal_mul_diagonal]

private theorem wave_indicator (W : Matrix F F ℂ) (hu : Wᴴ * W = 1)
    (H : F → Prop) [DecidablePred H] :
    let P := W * diagonal (fun i => if H i then (1 : ℂ) else 0) * Wᴴ
    P.IsHermitian ∧ P * P = P := by
  let f (i : F) := if H i then (1 : ℂ) else 0
  have hd : (diagonal f)ᴴ = diagonal f := by
    ext i j
    by_cases h : i = j
    · subst j
      simp only [conjTranspose_apply, diagonal_apply_eq, f]
      split <;> simp
    · simp [conjTranspose_apply, h, Ne.symm h]
  have hf : (fun i => f i * f i) = f := by
    funext i
    unfold f
    split <;> simp
  change (W * diagonal f * Wᴴ).IsHermitian ∧
    W * diagonal f * Wᴴ * (W * diagonal f * Wᴴ) = W * diagonal f * Wᴴ
  constructor
  · rw [Matrix.IsHermitian, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose,
      hd, Matrix.mul_assoc]
  · rw [wave_product W hu, hf]

theorem wave_band (W : Matrix F F ℂ) (E : F → ℝ) (hu : Wᴴ * W = 1) (a b : ℝ) :
    (waveBand W E a b).IsHermitian ∧ waveBand W E a b * waveBand W E a b = waveBand W E a b :=
  wave_indicator W hu (fun i => a < E i ∧ E i ≤ b)

theorem wave_below (W : Matrix F F ℂ) (E : F → ℝ) (hu : Wᴴ * W = 1) (b : ℝ) :
    (waveBelow W E b).IsHermitian ∧ waveBelow W E b * waveBelow W E b = waveBelow W E b :=
  wave_indicator W hu (fun i => E i ≤ b)

theorem wave_below_sub (W : Matrix F F ℂ) (E : F → ℝ) {a b : ℝ} (hab : a ≤ b) :
    waveBelow W E b - waveBelow W E a = waveBand W E a b := by
  rw [waveBelow, waveBelow, waveBand, ← Matrix.sub_mul, ← Matrix.mul_sub]
  congr 2
  ext i j
  by_cases hij : i = j
  · subst j
    simp only [Matrix.sub_apply, diagonal_apply_eq]
    rcases le_or_gt (E i) a with h|h
    · simp [h, h.trans hab, h.not_gt]
    · simp [h, h.not_ge]
  · simp [hij]

theorem wave_bands (W : Matrix F F ℂ) (E : F → ℝ) (hu : Wᴴ * W = 1)
    (t : T → ℝ) (A R : ℝ) (h : ∀ q r, q ≠ r → A + R ≤ |t q - t r|) :
    (∑ q, waveBand W E (t q - A) (t q + R)) ≤ 1 := by
  classical
  let P (q : T) := waveBand W E (t q - A) (t q + R)
  have he (q : T) : (P q).IsHermitian := (wave_band W E hu _ _).1
  have hi (q : T) : P q * P q = P q := (wave_band W E hu _ _).2
  have hz (q r : T) (hne : q ≠ r) : P q * P r = 0 := by
    unfold P waveBand
    rw [wave_product W hu]
    have h0 : (fun i => (if t q - A < E i ∧ E i ≤ t q + R then (1 : ℂ) else 0) *
        (if t r - A < E i ∧ E i ≤ t r + R then 1 else 0)) = (fun _ => 0) := by
      funext i
      by_cases hq : t q - A < E i ∧ E i ≤ t q + R
      · have hr : ¬(t r - A < E i ∧ E i ≤ t r + R) := by
          intro hr
          exact (not_lt_of_ge (h q r hne)) (abs_lt.mpr ⟨by linarith, by linarith⟩)
        simp [hr]
      · simp [hq]
    rw [h0, diagonal_zero, Matrix.mul_zero, Matrix.zero_mul]
  have hH : (∑ q, P q).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_sum]
    exact Finset.sum_congr rfl fun q _ => (he q).eq
  have hI : (∑ q, P q) * (∑ q, P q) = ∑ q, P q := by
    rw [Matrix.sum_mul]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [Matrix.mul_sum, Finset.sum_eq_single q, hi q]
    · exact fun r _ hne => hz q r hne.symm
    · simp
  have hf := Matrix.posSemidef_conjTranspose_mul_self (1 - ∑ q, P q)
  rw [conjTranspose_sub, conjTranspose_one, hH.eq, Matrix.sub_mul, Matrix.one_mul,
    Matrix.mul_sub, Matrix.mul_one, hI, sub_self, sub_zero] at hf
  exact sub_nonneg.mp hf.nonneg

end QuantumCommon
