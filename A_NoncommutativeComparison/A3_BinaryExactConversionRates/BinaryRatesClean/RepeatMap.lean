import LayerChoice

noncomputable section
namespace NearForms
open Matrix QCert QuantumCommon BlockDiagMemory JointGrid SingleSign CongruentForms
open TraceStates PeakForms ExteriorPowers RayForms Real
open scoped MatrixOrder ComplexOrder Kronecker
set_option maxHeartbeats 1500000

variable {D E : Type} [Fintype D] [DecidableEq D] [Fintype E] [DecidableEq E]
    {m n : ℕ}

def repeatMap (U : Matrix (Fin m → E) ↥(typeSet D m) ℂ)
    (V : Matrix (Fin n → E) ↥(typeSet D n) ℂ) :
    Matrix (Fin (m+n) → E) ↥(typeSet D (m+n)) ℂ :=
  permute (splitWord E m n) * ((U ⊗ₖ V) * binarySplit D m n)

theorem repeat_gram (U : Matrix (Fin m → E) ↥(typeSet D m) ℂ)
    (V : Matrix (Fin n → E) ↥(typeSet D n) ℂ) :
    (repeatMap U V)ᴴ * repeatMap U V =
      (binarySplit D m n)ᴴ * ((Uᴴ * U) ⊗ₖ (Vᴴ * V)) * binarySplit D m n := by
  let W := (U ⊗ₖ V) * binarySplit D m n
  let P := permute (splitWord E m n)
  have e : (P * W)ᴴ * (P * W) = Wᴴ * W := by
    rw [conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc Pᴴ,
      show Pᴴ * P = 1 from permute_iso _,Matrix.one_mul]
  refine e.trans ?_
  simp only [W,conjTranspose_mul,mul_kronecker_mul,conjTranspose_kronecker,Matrix.mul_assoc]

theorem repeat_contraction {U : Matrix (Fin m → E) ↥(typeSet D m) ℂ}
    {V : Matrix (Fin n → E) ↥(typeSet D n) ℂ} (hu : Uᴴ * U ≤ 1) (hv : Vᴴ * V ≤ 1) :
    (repeatMap U V)ᴴ * repeatMap U V ≤ 1 := by
  have e := tensor_order (posSemidef_conjTranspose_mul_self U)
    (posSemidef_conjTranspose_mul_self V) hu hv
  have b := (Matrix.le_iff.mp e).conjTranspose_mul_mul_same (binarySplit D m n)
  rw [Matrix.mul_sub,Matrix.sub_mul,one_kronecker_one,Matrix.mul_one,binary_iso] at b
  rw [repeat_gram]
  exact Matrix.le_iff.mpr b

end NearForms
#print axioms NearForms.repeatMap
#print axioms NearForms.repeat_gram
#print axioms NearForms.repeat_contraction