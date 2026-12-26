import ShiftNear
import ShiftScale

noncomputable section
namespace SlopeSufficiency
open Real Matrix QuantumFlags FlagSlopes FlagSplice FlagConstant FlagMixture FlagCompletion Filter Topology
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
set_option maxHeartbeats 2800000
variable {I O J : Type} [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O] [Fintype J]
  {X Y E : Matrix I I ℂ} {U V : Matrix O O ℂ} {s t h d r a b : ℝ}


variable {p q α δ c γ : ℝ} {T : Matrix O O ℂ}

def pair (A B : Matrix O O ℂ) : Jet Unit O := ⟨fun _ => A,fun _ => B⟩

omit [DecidableEq O] in
theorem pair_trace (tv : V.trace = 1) (a : ℝ) : (a • V).trace.re = a := by
  rw [trace_smul,tv,Complex.real_smul,mul_one,Complex.ofReal_re]

omit [DecidableEq O] in
theorem pair_zero (tv : V.trace = 1) (a : ℝ) : center V (a • V) = 0 := by
  rw [center_mul,center,tv,one_smul,sub_self,smul_zero]

omit [Fintype O] [DecidableEq O] in
theorem pair_output (U V : Matrix O O ℂ) (s c : ℝ) :
    (pair U V).output (fun _ => c) s = exp (s*c) • U + exp (-(s*c)) • V := by
  simp [pair,Jet.output]

omit [DecidableEq O] in
theorem pair_fixed (tv : V.trace = 1) (a b s c α : ℝ) :
    localError (pair (a • V) (b • V)) V V α (fun _ => c) s = 0 := by
  have v : center V V = 0 := by rw [center,tv,one_smul,sub_self]
  simp only [localError,pair_output,center_add,center_mul,v,smul_zero,add_zero,sub_zero]

omit [DecidableEq O] in
theorem pair_right (tu : U.trace = 1) (tv : V.trace = 1)
    {β : ℝ} (k : β * (1-r) = α) (s c : ℝ) :
    localError (pair ((β*exp (-(s*c))) • blend r U V) (β • V)) U V α (fun _ => c) s = 0 := by
  have v : center V V = 0 := by rw [center,tv,one_smul,sub_self]
  simp only [localError,pair_output,center_add,center_mul,v,smul_zero,add_zero,blend_center tu tv]
  rw [smul_smul,smul_smul]
  rw [show exp (s*c)*(β*exp (-(s*c)))*(1-r) = α by
    rw [mul_left_comm,← exp_add,add_neg_cancel,exp_zero,mul_one,k],sub_self]

omit [DecidableEq O] in
theorem pair_left (tu : U.trace = 1) (tv : V.trace = 1)
    {β : ℝ} (k : β * (1-r) = α) (s c : ℝ) :
    localError (pair (β • V) ((β*exp (-(s*c))) • blend r U V)) U V α (fun _ => c) (-s) = 0 := by
  have v : center V V = 0 := by rw [center,tv,one_smul,sub_self]
  simp only [localError,pair_output,center_add,center_mul,v,smul_zero,zero_add,blend_center tu tv,neg_mul,neg_neg]
  rw [smul_smul,smul_smul]
  rw [show exp (s*c)*(β*exp (-(s*c)))*(1-r) = α by
    rw [mul_left_comm,← exp_add,add_neg_cancel,exp_zero,mul_one,k],sub_self]

theorem pair_valid {A B : Jet Unit O}
    (a : Boundary A V (fun _ => c) s t)
    (b : Boundary B V (fun _ => c) (s-1) t)
    (e : t = 0 ∨ t = 1)
    (x : localError A U V α (fun _ => c) s = 0)
    (y : localError B V V α (fun _ => c) (s-1) = 0)
    (g : between p q r (offset s c γ 0) (offset (s-1) c γ 0))
    (h : 0 < δ) :
    Valid A B U V (fun _ => c) s p q α r δ c γ := by
  refine ⟨?_,by rwa [x,norm_zero],by rwa [y,norm_zero]⟩
  rwa [Jet.flow,Jet.flow,a.moment e,b.moment e]

omit [DecidableEq O] in
theorem pair_face {Z : Matrix O O ℂ} (u : InFace Z U) (v : InFace Z V) (a b : ℝ) :
    SupportedBy (pair (a • U) (b • V)) Z := by
  intro i
  constructor
  · intro A h
    simp [pair,Matrix.mul_smul,u A h]
  intro A h
  simp [pair,Matrix.mul_smul,v A h]

end SlopeSufficiency
