import ShiftModel
import ShiftPartial

noncomputable section
namespace SlopeSufficiency
open Real Matrix QuantumFlags FlagSlopes FlagSplice FlagConstant FlagMixture FlagCompletion Filter Topology
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
set_option maxHeartbeats 2800000
variable {I O J : Type} [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O] [Fintype J]
  {X Y E : Matrix I I ℂ} {U V : Matrix O O ℂ} {s t h d r a b : ℝ}


variable {p q α δ : ℝ} {T : Matrix O O ℂ}
  {A B : Jet J O} {D : Jet J I} {z : J → ℝ}

def SupportedBy (A : Jet J O) (U : Matrix O O ℂ) :=
  ∀ i, InFace U (A.up i) ∧ InFace U (A.down i)

omit [DecidableEq O] in
theorem output_face (g : SupportedBy A U) (z : J → ℝ) (s : ℝ) :
    InFace U (A.output z s) := by
  intro M w
  rw [Jet.output,Matrix.mul_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [Matrix.mul_add,Matrix.mul_smul,Matrix.mul_smul,(g i).1 M w,(g i).2 M w,
    smul_zero,smul_zero,add_zero]

omit [DecidableEq O] in
theorem output_pos (g : ∀ i, (A.up i).PosSemidef ∧ (A.down i).PosSemidef)
    (z : J → ℝ) (s : ℝ) : (A.output z s).PosSemidef :=
  (Finset.sum_nonneg fun i _ => add_nonneg
    (smul_nonneg (exp_pos _).le (g i).1.nonneg) (smul_nonneg (exp_pos _).le (g i).2.nonneg)).posSemidef

def localError (A : Jet J O) (U V : Matrix O O ℂ) (α : ℝ) (z : J → ℝ) (s : ℝ) :=
  α • center V U - center V (A.output z s)

omit [DecidableEq O] in
theorem error_face {W : Matrix O O ℂ} (k : SupportedBy A W) (u : InFace W U)
    (v : InFace W V) (α : ℝ) (z : J → ℝ) (s : ℝ) :
    InFace W (localError A U V α z s) := by
  intro M w
  simp only [localError,center,Matrix.mul_sub,Matrix.mul_smul,u M w,v M w,
    output_face k z s M w,smul_zero,sub_zero]

omit [DecidableEq O] in
theorem error_herm (hu : U.PosSemidef) (hv : V.PosSemidef)
    (g : ∀ i, (A.up i).PosSemidef ∧ (A.down i).PosSemidef)
    (α : ℝ) (z : J → ℝ) (s : ℝ) : (localError A U V α z s).IsHermitian :=
  ((center_hermitian hu hv).smul (by simp [IsSelfAdjoint])).sub
    (center_hermitian (output_pos g z s) hv)

theorem Model.correct (a : Model X Y E U V T p q α r δ)
    (hx : X.PosSemidef) (hy : Y.PosSemidef) (hu : U.PosSemidef) (hv : V.PosSemidef)
    (tv : V.trace = 1) (g : raw X Y D A B)
    (l : SupportedBy A (U+V)) (j : SupportedBy B V)
    (u : ‖localError A U V α z s‖ < δ) (v : ‖localError B V V α z (s-1)‖ < δ) :
    Correctable p q r V (defect A T V z s) (defect B V V z (s-1)) := by
  have e : InFace (U+V) U := by rw [add_comm]; exact subface hv hu
  have w := a.adjust (localError A U V α z s) (localError B V V α z (s-1))
    (error_herm hu hv (fun i => ⟨((g i).1.positive hx hy).1,((g i).2.positive hx hy).1⟩) _ _ _)
    (error_herm hv hv (fun i => ⟨((g i).1.positive hx hy).2,((g i).2.positive hx hy).2⟩) _ _ _)
    (error_face l e (subface hu hv) _ _ _)
    (error_face j (fun _ z => z) (fun _ z => z) _ _ _) u v
  have k : center V V = 0 := by rw [center,tv,one_smul,sub_self]
  rw [show defect A T V z s = center V T - α • center V U + localError A U V α z s by
    unfold defect localError; abel]
  have b : defect B V V z (s-1) = localError B V V α z (s-1) := by
    rw [defect,localError,k,smul_zero]
  rwa [b]

end SlopeSufficiency
