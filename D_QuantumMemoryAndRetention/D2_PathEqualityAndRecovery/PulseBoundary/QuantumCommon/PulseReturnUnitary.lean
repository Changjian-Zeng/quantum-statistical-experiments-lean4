import QuantumCommon.PulseReturnRegular
import Mathlib.Analysis.Calculus.Deriv.Star

noncomputable section
namespace QuantumCommon
open Matrix Filter Topology
open scoped Matrix.Norms.L2Operator
variable {ι κ τ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  [Fintype τ] [DecidableEq τ]
  {H L : PulseSpace ι κ} {Ω : Set ℂ} {F : ℂ → PulseSpace ι κ}
  {X : ℝ → Matrix ι ι ℂ} {Y : ℝ → Matrix κ κ ℂ}

theorem pulse_aux_regular {W : ℝ → Matrix τ τ ℂ} {D : Matrix τ τ ℂ}
    (hw : W 0 = 1) (hu : ∀ t, W t ∈ unitaryGroup τ ℂ)
    (dw : HasDerivAt W D 0) : Dᴴ = -D ∧ ∀ i j, ContinuousAt (fun t => W t i j) 0 := by
  have he : (fun x => star (W x)) * W = fun _ => 1 := funext fun t => (hu t).1
  have hd := dw.star.mul dw
  rw [he,hw,star_one,mul_one,one_mul] at hd
  have hz := hd.unique (hasDerivAt_const (0:ℝ) (1 : Matrix τ τ ℂ))
  refine ⟨eq_neg_of_add_eq_zero_left hz,?_⟩
  intro i j
  let E := (Matrix.entryLinearMap ℝ ℂ i j).toContinuousLinearMap
  exact E.continuous.continuousAt.comp dw.continuousAt

theorem pulse_strip_unitary (h : PulseStrip H L Ω F X Y)
    (hu : ∀ t : ℝ, star (F (t*Complex.I)) * F (t*Complex.I) = 1) :
    (∀ t, X t ∈ unitaryGroup ι ℂ) ∧ ∀ t, Y t ∈ unitaryGroup κ ℂ := by
  have hL : star (-L) = -L := by rw [star_neg,h.right]
  have hs (t : ℝ) : star (X t,Y t) * (X t,Y t) = 1 := by
    rw [h.samples,star_mul,star_mul]
    simp only [mul_assoc]
    rw [← mul_assoc (star (pulseRotation H t)),pulse_rotation_star h.left,one_mul,
      ← mul_assoc (star (F (t*Complex.I))),hu t,one_mul,pulse_rotation_star hL]
  exact ⟨fun t => ⟨congrArg Prod.fst (hs t),congrArg Prod.fst (mul_eq_one_comm.mp (hs t))⟩,
    fun t => ⟨congrArg Prod.snd (hs t),congrArg Prod.snd (mul_eq_one_comm.mp (hs t))⟩⟩

end QuantumCommon
