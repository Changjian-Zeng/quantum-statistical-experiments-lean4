import Mathlib

noncomputable section
namespace MultipleDecisions
open Matrix
open scoped MatrixOrder ComplexOrder
variable {H J : Type} [Fintype H] [Fintype J]

structure FrameSpan (F : Matrix H J ℂ) (P : Matrix H H ℂ) : Prop where
  hermitian : P.IsHermitian
  fixes : P * F = F
  factors : ∃ B : Matrix J H ℂ, P = F * B

theorem FrameSpan.square {F : Matrix H J ℂ} {P : Matrix H H ℂ} (h : FrameSpan F P) :
    P * P = P := by
  obtain ⟨B,e⟩ := h.factors
  calc
    _ = P * (F * B) := by rw [← e]
    _ = P := by rw [← Matrix.mul_assoc,h.fixes,← e]

theorem FrameSpan.unique {F : Matrix H J ℂ} {P Q : Matrix H H ℂ}
    (h : FrameSpan F P) (g : FrameSpan F Q) : P = Q := by
  obtain ⟨B,e⟩ := h.factors
  obtain ⟨D,f⟩ := g.factors
  have a : P * Q = Q := by rw [f,← Matrix.mul_assoc,h.fixes]
  have b : Q * P = P := by rw [e,← Matrix.mul_assoc,g.fixes]
  have c := congrArg Matrix.conjTranspose b
  rwa [conjTranspose_mul,h.hermitian.eq,g.hermitian.eq,a,eq_comm] at c

variable [DecidableEq J]

omit [Fintype H] in
theorem frame_inverse {G : Matrix J J ℂ} (h : G.IsHermitian) :
    ∃ Y : Matrix J J ℂ, Y.IsHermitian ∧ Y * G = G * Y ∧ G * Y * G = G := by
  let U := h.eigenvectorUnitary.val
  let v := fun i => (h.eigenvalues i : ℂ)
  let D := diagonal v
  let E := diagonal fun i => (v i)⁻¹
  have un : Uᴴ * U = 1 := h.eigenvectorUnitary.property.1
  have e : G = U * D * Uᴴ := h.spectral_theorem
  have se : Eᴴ = E := by
    ext i j
    by_cases f : i = j
    · subst j; simp [E,v]
    simp [E,f,Ne.symm f]
  have a : E * D = D * E := by
    unfold E D
    rw [diagonal_mul_diagonal,diagonal_mul_diagonal]
    exact congrArg diagonal (funext fun i => mul_comm _ _)
  have b : D * E * D = D := by
    unfold E D
    rw [diagonal_mul_diagonal,diagonal_mul_diagonal]
    apply congrArg diagonal
    funext i
    by_cases z : v i = 0 <;> simp [z]
  have m (A B : Matrix J J ℂ) :
      U*A*Uᴴ*(U*B*Uᴴ) = U*(A*B)*Uᴴ := by
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc,Matrix.mul_assoc _ Uᴴ U,un,Matrix.mul_one,
      Matrix.mul_assoc U A B]
  refine ⟨U*E*Uᴴ,?_,?_,?_⟩
  · rw [Matrix.IsHermitian,conjTranspose_mul,conjTranspose_mul,conjTranspose_conjTranspose,
      se,Matrix.mul_assoc]
  · rw [e,m,m,a]
  · rw [e,m,m,b]

theorem frame_span_exists (F : Matrix H J ℂ) :
    ∃ P : Matrix H H ℂ, FrameSpan F P ∧ P.trace.re ≤ (Fintype.card J : ℝ) := by
  let G := Fᴴ * F
  have gh : G.IsHermitian := (Matrix.posSemidef_conjTranspose_mul_self F).isHermitian
  obtain ⟨Y,hy,comm,inv⟩ := frame_inverse gh
  let P := F * Y * Fᴴ
  let Q := G * Y
  have hp : P.IsHermitian := by
    unfold Matrix.IsHermitian P
    rw [conjTranspose_mul,conjTranspose_mul,conjTranspose_conjTranspose,hy.eq,Matrix.mul_assoc]
  have hq : Q.IsHermitian := by
    unfold Matrix.IsHermitian Q
    rw [conjTranspose_mul,gh.eq,hy.eq,comm]
  have q : Q * Q = Q := by unfold Q; rw [← Matrix.mul_assoc,inv]
  have u : Fᴴ * (P * F - F) = 0 := by
    unfold P
    rw [Matrix.mul_sub,← Matrix.mul_assoc Fᴴ,← Matrix.mul_assoc Fᴴ,← Matrix.mul_assoc Fᴴ,
      Matrix.mul_assoc _ Fᴴ F,inv,sub_self]
  have bu : P * F = F := by
    apply sub_eq_zero.mp
    apply Matrix.conjTranspose_mul_self_eq_zero.mp
    rw [conjTranspose_sub,conjTranspose_mul,hp.eq,Matrix.sub_mul,u,sub_zero]
    have v : Fᴴ * P = Y * Fᴴ * F * Fᴴ := by
      unfold P
      rw [← Matrix.mul_assoc,← Matrix.mul_assoc,Matrix.mul_assoc Y Fᴴ F,comm]
    rw [v,Matrix.mul_assoc _ Fᴴ,u,Matrix.mul_zero]
  refine ⟨P,⟨hp,bu,⟨Y * Fᴴ, Matrix.mul_assoc _ _ _⟩⟩,?_⟩
  have h := (Complex.nonneg_iff.mp (Matrix.posSemidef_conjTranspose_mul_self
    (1-Q)).trace_nonneg).1
  rw [conjTranspose_sub,conjTranspose_one,hq.eq,Matrix.sub_mul,Matrix.one_mul,Matrix.mul_sub,
    Matrix.mul_one,q,sub_self,sub_zero,trace_sub,trace_one,Complex.sub_re,Complex.natCast_re] at h
  rw [show P.trace = Q.trace from trace_mul_cycle F Y Fᴴ]
  exact sub_nonneg.mp h

end MultipleDecisions
