import FrameTrace

noncomputable section
namespace MultipleDecisions
open Matrix Real
open scoped MatrixOrder ComplexOrder
variable {H J : Type} [Fintype H] [Fintype J] [DecidableEq H]
  {A E P : Matrix H H ℂ} {F : Matrix H J ℂ} {a : ℝ}

theorem frame_cut_cap (h : FrameSpan F P)
    (hn : 0 ≤ a) (ha : A.IsHermitian)
    {d : J → ℝ} (he : ∀ i j, (A*F) i j = F i j * (d j : ℂ)) (hd : ∀ j, d j ≤ a) :
    (a • (1:Matrix H H ℂ) - P*A*P).PosSemidef := by
  let U := ha.eigenvectorUnitary.val
  let x := ha.eigenvalues
  let D := diagonal (fun i => (x i : ℂ))
  have vl : Uᴴ * U = 1 := ha.eigenvectorUnitary.property.1
  have vr : U * Uᴴ = 1 := ha.eigenvectorUnitary.property.2
  have sp : A = U * D * Uᴴ := ha.spectral_theorem
  have sub : Uᴴ * A = D * Uᴴ :=
    (congrArg (Uᴴ * ·) sp).trans (by rw [← Matrix.mul_assoc,← Matrix.mul_assoc,vl,Matrix.one_mul])
  have z (i) (hi : a < x i) (j) : (Uᴴ * F) i j = 0 := by
    have e : D * (Uᴴ * F) = Uᴴ * (A * F) := by
      rw [← Matrix.mul_assoc,← sub,Matrix.mul_assoc]
    have k := congrArg (fun M => M i j) e
    change (diagonal (fun i => (x i : ℂ)) * (Uᴴ * F)) i j = (Uᴴ * (A * F)) i j at k
    rw [diagonal_mul,Matrix.mul_apply,Matrix.mul_apply] at k
    simp only [he,← mul_assoc,← Finset.sum_mul] at k
    have eq : (x i : ℂ) * (Uᴴ * F) i j = (d j : ℂ) * (Uᴴ * F) i j := by
      rw [mul_comm (d j : ℂ)]
      exact k
    by_contra ne
    exact (lt_of_le_of_lt (hd j) hi).ne (Complex.ofReal_injective (mul_right_cancel₀ ne eq)).symm
  let V := Uᴴ * P
  have v0 (i) (hi : a < x i) (j) : V i j = 0 := by
    obtain ⟨B,b⟩ := h.factors
    unfold V
    rw [b,← Matrix.mul_assoc,Matrix.mul_apply]
    simp [z i hi]
  let W := diagonal (fun i => (↑(max (a-x i) 0) : ℂ))
  have pw : W.PosSemidef := Matrix.PosSemidef.diagonal (fun i =>
    Complex.nonneg_iff.mpr ⟨le_max_right _ _,rfl⟩)
  have eq : W * V = a • V - D * V := by
    ext i j
    unfold W D
    rw [diagonal_mul,Matrix.sub_apply,Matrix.smul_apply,diagonal_mul,Complex.real_smul]
    rcases le_or_gt (x i) a with l|l
    · rw [max_eq_left (sub_nonneg.mpr l),Complex.ofReal_sub,sub_mul]
    rw [v0 i l,mul_zero,mul_zero,mul_zero,sub_zero]
  have mid : (a • P - P*A*P).PosSemidef := by
    have r := pw.conjTranspose_mul_mul_same V
    rw [Matrix.mul_assoc,eq,Matrix.mul_sub,Matrix.mul_smul] at r
    have q : Vᴴ * V = P := by
      unfold V
      rw [conjTranspose_mul,h.hermitian.eq,conjTranspose_conjTranspose,← Matrix.mul_assoc,
        Matrix.mul_assoc P,vr,Matrix.mul_one,h.square]
    have p : Vᴴ * (D * V) = P*A*P := by
      unfold V
      rw [conjTranspose_mul,h.hermitian.eq,conjTranspose_conjTranspose]
      exact (by rw [sp]; simp only [Matrix.mul_assoc])
    rwa [q,p] at r
  have rest : (1-P).PosSemidef := by
    have k := Matrix.posSemidef_conjTranspose_mul_self (1-P)
    rwa [conjTranspose_sub,conjTranspose_one,h.hermitian.eq,Matrix.sub_mul,Matrix.one_mul,
      Matrix.mul_sub,Matrix.mul_one,h.square,sub_self,sub_zero] at k
  have g := (rest.smul hn).add mid
  rwa [smul_sub,sub_add_sub_cancel] at g

omit [DecidableEq H] in
theorem frame_cut_reduces (h : FrameSpan F P) (ha : A.IsHermitian)
    {d : J → ℝ} (he : ∀ i j, (A*F) i j = F i j * (d j : ℂ)) :
    Commute P A := by
  classical
  let D := diagonal (fun j => (d j : ℂ))
  have v : A*F = F*D := by
    ext i j
    unfold D
    rw [mul_diagonal,he]
  have e : P*A*P = A*P := by
    obtain ⟨B,b⟩ := h.factors
    rw [Matrix.mul_assoc P A]
    have r : A*P = F*(D*B) := by rw [b,← Matrix.mul_assoc,v,Matrix.mul_assoc]
    rw [r,← Matrix.mul_assoc,h.fixes]
  have q := congrArg Matrix.conjTranspose e
  rw [conjTranspose_mul,conjTranspose_mul,conjTranspose_mul,h.hermitian.eq,
    ha.eq,← Matrix.mul_assoc,e] at q
  exact q.symm

end MultipleDecisions
