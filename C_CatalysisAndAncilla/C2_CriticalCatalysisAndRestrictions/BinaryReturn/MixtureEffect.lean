import FlagCompletion

noncomputable section
namespace FlagMixture
open Matrix QuantumFlags FlagSlopes FlagCompletion
open scoped ComplexOrder MatrixOrder Kronecker
set_option maxHeartbeats 1400000

variable {I O : Type} [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O]
  {X Y E : Matrix I I ℂ} {U V : Matrix O O ℂ} {θ : ℝ}

def Exclusive (X Y : Matrix I I ℂ) : Prop := ∃ v, Y *ᵥ v = 0 ∧ X *ᵥ v ≠ 0

structure Detect (X Y E : Matrix I I ℂ) (θ : ℝ) : Prop where
  pos : 0 < θ
  small : θ < 1
  good : E.PosSemidef
  cap : E ≤ 1
  left : (X * E).trace = θ
  right : (Y * E).trace = 0

theorem detect_exists (hx : X.PosSemidef) (h : Exclusive X Y) :
    ∃ θ E, Detect X Y E θ := by
  obtain ⟨v,y,x⟩ := h
  let A := vecMulVec v (star v)
  have p := posSemidef_vecMulVec_self_star v
  have l : (X * A).trace = star v ⬝ᵥ X *ᵥ v := by
    rw [show A = vecMulVec v (star v) from rfl,mul_vecMulVec,trace_vecMulVec,dotProduct_comm]
  have q : 0 < (X * A).trace := by
    rw [l]
    exact lt_of_le_of_ne (hx.dotProduct_mulVec_nonneg v) (fun t =>
      x (hx.dotProduct_mulVec_zero_iff.mp t.symm))
  have z : (Y * A).trace = 0 := by
    rw [show A = vecMulVec v (star v) from rfl,mul_vecMulVec,y,trace_vecMulVec,zero_dotProduct]
  let a := (X * A).trace.re
  let c := A.trace.re + a + 1
  have ha : 0 < a := (Complex.pos_iff.mp q).1
  have b : 0 ≤ A.trace.re := (Complex.nonneg_iff.mp p.trace_nonneg).1
  have hc : 0 < c := by unfold c; linarith
  refine ⟨c⁻¹ * a,c⁻¹ • A,⟨mul_pos (inv_pos.mpr hc) ha,?_,p.smul (inv_pos.mpr hc).le,?_,?_,?_⟩⟩
  · rw [inv_mul_lt_iff₀ hc]
    unfold c
    linarith
  · have u := trace_bound p (show A.trace.re ≤ c from by unfold c; linarith)
    simpa only [inv_smul_smul₀ hc.ne'] using
      smul_le_smul_of_nonneg_left u (inv_pos.mpr hc).le
  · have t : (X * A).trace = (a : ℂ) := Complex.ext rfl (Complex.pos_iff.mp q).2.symm
    rw [Matrix.mul_smul,trace_smul,Complex.real_smul,t,Complex.ofReal_mul]
  rw [Matrix.mul_smul,trace_smul,z,smul_zero]

def blend (d : ℝ) (U V : Matrix O O ℂ) := (1-d) • U + d • V

theorem prepare (h : Detect X Y E θ) (tx : X.trace = 1) (ty : Y.trace = 1)
    (hu : U.PosSemidef) (hv : V.PosSemidef) (tu : U.trace = 1) (tv : V.trace = 1) :
    CommonChannel X Y (blend θ V U) V := by
  let F : Bool → Matrix I I ℂ := fun j => if j then E else 1-E
  let W : Bool → Matrix O O ℂ := fun j => if j then U else V
  have l : (X * (1-E)).trace = ((1-θ:ℝ):ℂ) := by
    rw [Matrix.mul_sub,Matrix.mul_one,trace_sub,tx,h.left,Complex.ofReal_sub,Complex.ofReal_one]
  have r : (Y * (1-E)).trace = 1 := by
    rw [Matrix.mul_sub,Matrix.mul_one,trace_sub,ty,h.right,sub_zero]
  refine measure_prepare F W ?_ ?_ ?_ ?_ X Y _ _ ?_ ?_
  · rintro (_|_)
    · exact (sub_nonneg.mpr h.cap).posSemidef
    exact h.good
  · simp [F]
  · rintro (_|_)
    · exact hv
    exact hu
  · rintro (_|_)
    · exact tv
    exact tu
  · ext i j
    simp [F,W,l,h.left,blend,Complex.real_smul,add_comm]
  simp [F,W,r,h.right]

end FlagMixture
