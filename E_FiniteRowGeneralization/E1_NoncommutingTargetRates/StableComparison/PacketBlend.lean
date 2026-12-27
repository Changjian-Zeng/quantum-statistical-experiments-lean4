import PacketWeights
import MixtureScale.Observations

noncomputable section
namespace PacketSystems
open Matrix QCert BlockDiagMemory JointGrid QuantumCommon
open RowCompare (Layer layer_plus layer_times)
open scoped MatrixOrder ComplexOrder Kronecker
set_option maxHeartbeats 300000
variable {L : Type}

def flagged {p : ℝ} (hp : p ∈ Set.Ioo (0:ℝ) 1) (A B : States L) : States L := by
  let U := PacketSystems.join (weight L (1-p) (sub_pos.mpr hp.2)) A.val
  let V := PacketSystems.join (weight L p hp.1) B.val
  refine ⟨stack U V,fun i => ?_⟩
  change (fromBlocks (((1-p) • (1 : Sq Unit)) ⊗ₖ A.val.val.val i) 0 0
    ((p • (1 : Sq Unit)) ⊗ₖ B.val.val.val i)).trace = 1
  rw [flag_trace,trace_kronecker,trace_kronecker,A.property,B.property,mul_one,mul_one,
    weight_trace,weight_trace,← Complex.ofReal_add,sub_add_cancel,Complex.ofReal_one]

def blend (p : ℝ) (A B : States L) : States L :=
  if hp : p ∈ Set.Ioo (0:ℝ) 1 then flagged hp A B else if p=1 then B else A

theorem mass_blend {p : ℝ} (hp : p ∈ Set.Ioo (0:ℝ) 1) (A B : States L) :
    mass (blend p A B) = state (weight L (1-p) (sub_pos.mpr hp.2)) * mass A +
      state (weight L p hp.1) * mass B := by
  rw [blend,dite_eq_left hp]
  rfl

def layer (A : States L) := Layer.block (mass A)

theorem layer_blend {p : ℝ} (hp : p ∈ Set.Icc (0:ℝ) 1) (A B : States L) :
    layer (blend p A B) = coef L (1-p) * layer A + coef L p * layer B := by
  rcases hp.1.eq_or_lt with e|l
  · rw [← e]
    simp [blend,coef_zero,coef_one]
  rcases hp.2.eq_or_lt with e|r
  · rw [e]
    simp [blend,coef_zero,coef_one]
  unfold layer coef
  rw [mass_blend ⟨l,r⟩,dite_eq_left (sub_pos.mpr r),dite_eq_left l,
    layer_plus,layer_times,layer_times]

theorem layer_pair (A B : States L) : layer (pair A B) = layer A * layer B := rfl

def PeakRule (f : States L → ℝ) := ∀ p ∈ MixtureScale.J, ∀ A B : States L,
  f (blend p A B) = max (f A) (f B)

def AffineRule (f : States L → ℝ) := ∀ p ∈ MixtureScale.I, ∀ A B : States L,
  f (blend p A B) = (1-p)*f A + p*f B

theorem blend_recover {p : ℝ} (hp : p ∈ Set.Ioo (0:ℝ) 1) (A B : States L)
    {i j : L} (e : (blend p A B).val.val.val i = (blend p A B).val.val.val j) :
    B.val.val.val i = B.val.val.val j := by
  rw [blend,dite_eq_left hp] at e
  ext x y : 1
  let m : B.val.val.D → ((Unit × A.val.val.D) ⊕ (Unit × B.val.val.D)) := fun a => Sum.inr ((),a)
  have t := congrArg (fun M : Sq ((Unit × A.val.val.D) ⊕ (Unit × B.val.val.D)) => M (m x) (m y)) e
  change ((p • (1 : Sq Unit)) ⊗ₖ B.val.val.val i) ((),x) ((),y) =
    ((p • (1 : Sq Unit)) ⊗ₖ B.val.val.val j) ((),x) ((),y) at t
  simp only [kroneckerMap_apply,Matrix.smul_apply,Matrix.one_apply_eq,Complex.real_smul,mul_one] at t
  exact mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hp.1.ne') t

end PacketSystems
