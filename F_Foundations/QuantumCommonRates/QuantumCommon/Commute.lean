import QuantumCommon.Core

/-! Finite algebraic step in the fixed-side-information argument.
The simultaneous identities of the dual optimizer are hypotheses here. -/

noncomputable section
namespace QuantumCommon
open Matrix

section Unmix

variable {ι d : Type} [Fintype ι] [DecidableEq ι]

/-- Isolating the input index uses the same p across the entire family. -/
theorem unmix_zero {p : Matrix ι ι ℝ} (hp : IsUnit p) (A : ι → Matrix d d ℂ)
    (h : ∀ t, ∑ i, p i t • A i = 0) (j : ι) : A j = 0 := by
  obtain ⟨q,hq⟩ := hp.exists_right_inv
  calc
    A j = ∑ i, (p * q) i j • A i := by simp [hq, Matrix.one_apply, ite_smul]
    _ = ∑ t, q t j • ∑ i, p i t • A i := by
      simp only [Matrix.mul_apply, Finset.sum_smul, Finset.smul_sum, smul_smul]
      rw [Finset.sum_comm]
      simp only [mul_comm]
    _ = 0 := by simp [h]

variable [Fintype d] [DecidableEq d]

/-- Dual equations for a fixed K and for the identity with the very same
W imply commutation, without a self-adjointness assumption. -/
theorem dual_commute {p : Matrix ι ι ℝ} (hp : IsUnit p)
    (H T W : ι → Matrix d d ℂ) (ht : ∀ i, IsUnit (T i)) (K : Matrix d d ℂ)
    (h1 : ∀ t, ∑ i, p i t • (H i * T i) = W t)
    (hK : ∀ t, ∑ i, p i t • (H i * K * T i) = K * W t)
    (j : ι) : H j * K = K * H j := by
  apply (ht j).mul_right_cancel
  apply sub_eq_zero.mp
  apply unmix_zero hp (fun i => H i * K * T i - K * H i * T i) _ j
  intro t
  simp only [smul_sub, Finset.sum_sub_distrib, hK]
  rw [← h1 t, Matrix.mul_sum]
  simp only [Matrix.mul_smul, Matrix.mul_assoc, sub_self]

end Unmix

section Words

variable {σ δ : Type} [Fintype σ] [DecidableEq σ] [Fintype δ] [DecidableEq δ]

/-- The matrix unit |a⟩⟨b| at a single site and identity elsewhere. -/
def siteUnit (j : σ) (a b : δ) : Matrix (σ → δ) (σ → δ) ℂ :=
  Matrix.of fun x y => if x j = a ∧ Function.update x j b = y then 1 else 0

omit [Fintype δ] in
private theorem site_flip (j : σ) (a b : δ) (x y : σ → δ) :
    siteUnit j a b x y = siteUnit j b a y x := by
  simp only [siteUnit, of_apply]
  congr 1
  apply propext
  constructor
  · rintro ⟨rfl,rfl⟩
    simp
  · rintro ⟨rfl,rfl⟩
    simp

private theorem site_left (j : σ) (a b : δ) (H : Matrix (σ → δ) (σ → δ) ℂ)
    (x y : σ → δ) : (siteUnit j a b * H) x y =
      if x j = a then H (Function.update x j b) y else 0 := by
  by_cases h : x j = a <;> simp [Matrix.mul_apply,siteUnit,h]

private theorem site_right (j : σ) (a b : δ) (H : Matrix (σ → δ) (σ → δ) ℂ)
    (x y : σ → δ) : (H * siteUnit j a b) x y =
      if y j = b then H x (Function.update y j a) else 0 := by
  rw [Matrix.mul_apply]
  simp only [site_flip j a b _ y]
  by_cases h : y j = b <;> simp [siteUnit,h]

theorem site_scalar (H : Matrix (σ → δ) (σ → δ) ℂ)
    (hc : ∀ j a b, H * siteUnit j a b = siteUnit j a b * H) : ∃ c : ℂ, H = c • 1 := by
  have hoff (x y : σ → δ) (hxy : x ≠ y) : H x y = 0 := by
    obtain ⟨j,hj⟩ := Function.ne_iff.mp hxy
    have h := congrArg (fun M => M x y) (hc j (x j) (x j))
    simpa [site_left,site_right,hj.symm] using h.symm
  have step (x : σ → δ) (j : σ) (b : δ) :
      H (Function.update x j b) (Function.update x j b) = H x x := by
    have h := congrArg (fun M => M x (Function.update x j b)) (hc j (x j) b)
    simpa [site_left,site_right] using h.symm
  have hdiag (x y : σ → δ) : H x x = H y y := by
    have hr (s : Finset σ) : H (s.piecewise x y) (s.piecewise x y) = H y y := by
      induction s using Finset.induction_on with
      | empty => simp
      | @insert j s _ ih =>
        rw [Finset.piecewise_insert, step, ih]
    simpa using hr Finset.univ
  cases isEmpty_or_nonempty (σ → δ) with
  | inl h =>
    refine ⟨0, ?_⟩
    ext x
    exact isEmptyElim x
  | inr h =>
    obtain ⟨y⟩ := h
    refine ⟨H y y, ?_⟩
    ext x z
    by_cases hx : x = z
    · subst z
      simpa using hdiag x y
    · simp [hx,hoff x z hx]

/-- The identity equation follows from the same-site diagonal equations. -/
theorem site_sum (j : σ) : (∑ a : δ, siteUnit j a a) = 1 := by
  ext x y
  simp only [Matrix.sum_apply, siteUnit, Matrix.of_apply, ite_and]
  simp [Matrix.one_apply]

/-- The dual family may depend on the position, but is common to all local
matrix units at that position. Summing over diagonal units recovers K = I. -/
theorem dual_site_scalar {ι : Type} [Fintype ι] [DecidableEq ι]
    {p : Matrix ι ι ℝ} (hp : IsUnit p)
    (H T : ι → Matrix (σ → δ) (σ → δ) ℂ) (ht : ∀ i, IsUnit (T i))
    (heq : ∀ j : σ, ∃ W : ι → Matrix (σ → δ) (σ → δ) ℂ, ∀ a b : δ, ∀ t,
      (∑ i, p i t • (H i * siteUnit j a b * T i)) = siteUnit j a b * W t)
    (u : ι) : ∃ c : ℂ, H u = c • 1 := by
  apply site_scalar
  intro j a b
  obtain ⟨W,hW⟩ := heq j
  refine dual_commute hp H T W ht _ ?_ (hW a b) u
  intro t
  have he := Finset.sum_congr (s₁ := Finset.univ) rfl (fun a _ => hW a a t)
  rw [Finset.sum_comm, ← Matrix.sum_mul, site_sum, Matrix.one_mul] at he
  simp only [← Finset.smul_sum, ← Matrix.sum_mul, ← Matrix.mul_sum, site_sum,
    Matrix.mul_one] at he
  exact he

end Words

end QuantumCommon

