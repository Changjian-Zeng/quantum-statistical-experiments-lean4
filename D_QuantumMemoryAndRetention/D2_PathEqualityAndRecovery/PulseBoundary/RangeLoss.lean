import AcceptanceBound
noncomputable section
namespace LieMemory
open Matrix MeasureTheory BlockDiagMemory
open scoped MatrixOrder ComplexOrder
variable {d n m e : ℕ} {A D q δ : ℝ}
  {ι ο : Type} [Fintype ι] [Fintype ο] [DecidableEq ι] [DecidableEq ο]
  {B : ℝ → Coordinates (2*e) → Space d} {x₀ : Coordinates (2*e)}
  {Φ : CPTPMap ι ο} (S : Rotation Φ n m e B x₀ δ A D q)

section
open scoped Matrix.Norms.L2Operator

def Rotation.inputRoot := CFC.sqrt S.R

theorem Rotation.root_square : S.inputRoot * S.inputRootᴴ = S.R := by
  have herm := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg S.R)).isHermitian
  rw [inputRoot,herm.eq]
  exact CFC.sqrt_mul_sqrt_self _ (Matrix.nonneg_iff_posSemidef.mpr S.state.1)

end

open scoped Matrix.Norms.Frobenius

omit [DecidableEq ι] [DecidableEq ο] in
theorem square_trace (X : Matrix ο ι ℂ) : (X * Xᴴ).trace.re = ‖X‖^2 := by
  rw [Matrix.frobenius_norm_def,← Real.sqrt_eq_rpow,Real.sq_sqrt (by positivity)]
  simp [Matrix.trace,Matrix.mul_apply,Complex.re_sum,Complex.sq_norm,
    Complex.normSq_apply]

omit [DecidableEq ι] [DecidableEq ο] in
theorem projected_square {Q : Matrix ο ο ℂ} (hQ : Qᴴ = Q) (hqq : Q * Q = Q)
    (X : Matrix ο ι ℂ) :
    (Q * (X * Xᴴ)).trace.re = ((Q*X)*(Q*X)ᴴ).trace.re := by
  rw [conjTranspose_mul,hQ,← Matrix.mul_assoc (Q * X),Matrix.trace_mul_cycle,
    ← Matrix.mul_assoc Q Q,hqq]
  simp only [Matrix.mul_assoc]

omit [DecidableEq ι] in
theorem range_bound {P U : Matrix ο ο ℂ} (hp : Pᴴ = P) (pp : P * P = P)
    (pos : 0 ≤ P) (unit : Uᴴ * U = 1) (F V : Matrix ο ι ℂ)
    (covers : P * (U * F) = U * F) :
    ((1-P) * (U * (V * Vᴴ) * Uᴴ)).trace.re ≤ ‖F - V‖^2 := by
  let Q := 1-P
  have hQ : Qᴴ = Q := by unfold Q; rw [conjTranspose_sub,conjTranspose_one,hp]
  have hqq : Q * Q = Q := by
    unfold Q
    rw [Matrix.sub_mul,Matrix.one_mul,Matrix.mul_sub,Matrix.mul_one,pp,sub_self,sub_zero]
  have same : Q * (U * (V - F)) = Q * (U * V) := by
    have vanish : Q * (U * F) = 0 := by
      unfold Q
      rw [Matrix.sub_mul,Matrix.one_mul,covers,sub_self]
    rw [Matrix.mul_sub,Matrix.mul_sub,vanish,sub_zero]
  let X := U * (V - F)
  have cmp := pair_mono (sub_le_self (1 : Matrix ο ο ℂ) pos)
    (Matrix.nonneg_iff_posSemidef.mpr (Matrix.posSemidef_self_mul_conjTranspose X))
  change (Q * (X * Xᴴ)).trace.re ≤ _ at cmp
  rw [projected_square hQ hqq,Matrix.one_mul] at cmp
  unfold X at cmp
  rw [same,conjTranspose_mul U (V - F),← Matrix.mul_assoc (U * _),trace_mul_cycle _ _ Uᴴ] at cmp
  rw [show U * (V * Vᴴ) * Uᴴ = (U*V)*(U*V)ᴴ by
      rw [conjTranspose_mul]; simp only [Matrix.mul_assoc],projected_square hQ hqq]
  refine cmp.trans_eq ?_
  simp only [← Matrix.mul_assoc,unit,Matrix.one_mul]
  rw [square_trace,norm_sub_rev]

def Rotation.origin (j : Fin Φ.krausLen) := Φ.kraus j * S.inputRoot

def Rotation.edge (W : Sample e → Matrix ι ι ℂ) (z : Sample e) (j : Fin Φ.krausLen) :=
  (S.U z)ᴴ * Φ.kraus j * W z

theorem Rotation.edge_range (W : Sample e → Matrix ι ι ℂ) (z : Sample e)
    (j : Fin Φ.krausLen) :
    S.U z * S.edge W z j = Φ.kraus j * W z := by
  have h : S.U z * (S.U z)ᴴ = 1 := mul_eq_one_comm.mp (S.unit z)
  rw [edge,← Matrix.mul_assoc,← Matrix.mul_assoc,h,Matrix.one_mul]

theorem Rotation.origin_square (j : Fin Φ.krausLen) :
    S.origin j * (S.origin j)ᴴ = S.base j := by
  rw [origin,conjTranspose_mul,← Matrix.mul_assoc,Matrix.mul_assoc (Φ.kraus j) S.inputRoot,
    S.root_square]
  rfl

def Rotation.edgeDistance (W : Sample e → Matrix ι ι ℂ) (z : Sample e) :=
  ∑ j, ‖S.edge W z j - S.origin j‖^2

theorem Rotation.pointwise (W : Sample e → Matrix ι ι ℂ) (z : Sample e) :
    S.loss z ≤ S.edgeDistance W z := by
  apply Finset.sum_le_sum
  intro j _
  let P := S.frame j * (S.frame j)ᴴ
  have h : Pᴴ = P := by unfold P; rw [conjTranspose_mul,conjTranspose_conjTranspose]
  have pp : P * P = P := by
    unfold P
    rw [Matrix.mul_assoc,← Matrix.mul_assoc (S.frame j)ᴴ,S.iso,Matrix.one_mul]
  have pos : 0 ≤ P := Matrix.nonneg_iff_posSemidef.mpr
    (Matrix.posSemidef_self_mul_conjTranspose _)
  have covers : P * (S.U z * S.edge W z j) = S.U z * S.edge W z j := by
    unfold P
    rw [S.edge_range,← Matrix.mul_assoc,S.covers]
  unfold part
  rw [← S.origin_square]
  exact range_bound h pp pos (S.unit z) _ _ covers

omit [DecidableEq ι] [DecidableEq ο] in
theorem difference_square (X Y : Matrix ο ι ℂ) :
    ‖X - Y‖^2 = (X * Xᴴ).trace.re + (Y * Yᴴ).trace.re - 2 * (X * Yᴴ).trace.re := by
  have swap : (Y * Xᴴ).trace.re = (X * Yᴴ).trace.re := by
    have h : Y * Xᴴ = (X * Yᴴ)ᴴ := by
      rw [conjTranspose_mul,conjTranspose_conjTranspose]
    rw [h,trace_conjTranspose,Complex.star_def,Complex.conj_re]
  rw [← square_trace,conjTranspose_sub,Matrix.sub_mul,Matrix.mul_sub,Matrix.mul_sub]
  simp only [trace_sub,Complex.sub_re,swap]
  ring

def Rotation.defect (W : Sample e → Matrix ι ι ℂ) (z : Sample e) :=
  1 - ∑ j, (S.edge W z j * (S.origin j)ᴴ).trace.re

theorem Rotation.edge_trace {W : Sample e → Matrix ι ι ℂ} {z : Sample e}
    (right : W z * (W z)ᴴ = S.R) (j : Fin Φ.krausLen) :
    (S.edge W z j * (S.edge W z j)ᴴ).trace.re = S.weight j := by
  have h : S.U z * (S.U z)ᴴ = 1 := mul_eq_one_comm.mp (S.unit z)
  rw [edge,conjTranspose_mul,conjTranspose_mul,conjTranspose_conjTranspose]
  simp only [← Matrix.mul_assoc]
  rw [Matrix.mul_assoc ((S.U z)ᴴ * Φ.kraus j),right,trace_mul_cycle _ _ (S.U z)]
  simp only [← Matrix.mul_assoc,h,Matrix.one_mul]
  rfl

theorem Rotation.edge_identity {W : Sample e → Matrix ι ι ℂ} {z : Sample e}
    (right : W z * (W z)ᴴ = S.R) :
    S.edgeDistance W z = 2 * S.defect W z := by
  simp only [edgeDistance,defect,difference_square,S.edge_trace right,S.origin_square,
    Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum]
  have h : ∑ j, (S.base j).trace.re = 1 := S.total
  rw [S.total,h]
  ring

end LieMemory
