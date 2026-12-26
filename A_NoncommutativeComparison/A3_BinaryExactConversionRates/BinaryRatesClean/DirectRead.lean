import SourceMoment
import TargetMoment
import SampledOrder

noncomputable section
namespace WordFixed
open Matrix QuantumCommon QCert BlockDiagMemory RegularBridge WindowBridge Real
open scoped MatrixOrder ComplexOrder
set_option maxHeartbeats 3500000

variable {D O F U E L : Type} [Fintype D] [DecidableEq D] [Fintype O] [DecidableEq O]
    [Fintype F] [DecidableEq F] [Fintype U] [DecidableEq U] [Fintype E] [Fintype L]
    {W : E → Matrix D F ℂ} {V : L → Matrix O U ℂ} {N : ℕ} {s g t : ℝ}

theorem direct_sign [Nonempty U] (c : LeftData W) (Γ : CPTPMap D O) (b : LeftData V)
    {X : Sq D} {Y : Sq O} {A : Sq F} {B : Sq U} (ha : 0 ≤ A) (hb : 0 ≤ B)
    (hs : -1 < s) (hu : s < 1) (ne : s ≠ 0)
    (net : GridEstimate Γ X Y N g s) (mx : X ∈ leftSpace W) (ma : Xᴴ ∈ leftSpace W)
    (src : ∀ j, W j * A = weightedForm (RegularBridge.colMass W) s X * W j)
    (tgt : ∀ j, V j * B = weightedForm (RegularBridge.colMass V) s Y * V j)
    (ht : g/4*N + log (Fintype.card U) ≤ t) :
    let C := meanDualApply (direct_map c Γ b) B
    (0 < s → exp (-s*t) • C ≤ A) ∧ (s < 0 → A ≤ exp (-s*t) • C) := by
  intro C
  have cp : C.PosSemidef := Matrix.posSemidef_sum _ fun _ _ =>
    hb.posSemidef.conjTranspose_mul_mul_same _
  have hv : 0 < (Fintype.card U:ℝ) := by positivity
  have e (z : F → ℂ) : Signed s (exp (-s*(g/4*N + log (Fintype.card U))) *
      (star z ⬝ᵥ (C *ᵥ z)).re) (star z ⬝ᵥ (A *ᵥ z)).re := by
    obtain ⟨P,x,p,pt,hx,ex,lo⟩ := source_moment c mx ma hu ne src z
    obtain ⟨Q,y,q,qt,hy,ey,up⟩ := target_moment c Γ b hs hu ne tgt z
    have grid := net _ ((kraus_channel W c.gram).apply_posSemidef (pure_pos z))
      P x Q y p pt hx q qt hy ex ey
    have step := ((up.scale (exp_pos (-s*(g/4*N))).le).trans grid).trans lo
    rw [Real.rpow_def_of_pos hv,← mul_assoc,← exp_add,mul_comm (log _),← mul_add] at step
    exact step
  have pos (z : F → ℂ) : 0 ≤ (star z ⬝ᵥ (C *ᵥ z)).re :=
    (Complex.nonneg_iff.mp (cp.dotProduct_mulVec_nonneg z)).1
  constructor
  · intro sp
    apply read_pos ha.posSemidef.1 cp.1
    exact fun z => le_trans (mul_le_mul_of_nonneg_right
      (exp_le_exp.mpr (mul_le_mul_of_nonpos_left ht (by linarith : -s ≤ 0))) (pos z)) ((e z).1 sp)
  · intro sn
    apply read_neg ha.posSemidef.1 cp.1
    exact fun z => ((e z).2 sn).trans (mul_le_mul_of_nonneg_right
      (exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht (by linarith : 0 ≤ -s))) (pos z))

end WordFixed
#print axioms WordFixed.direct_sign
