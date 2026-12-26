import QuantumCommon.AtLink
import QuantumCommon.AtForwardTagged
import QuantumCommon.AtReturnPack
noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory QCert Real
open scoped ComplexOrder MatrixOrder Kronecker
set_option maxHeartbeats 2000000
variable {D : Type} [Fintype D] [DecidableEq D]

variable {I O H J : Type} [Fintype I] [Fintype O] [Fintype H] [Fintype J]
    [DecidableEq I] [DecidableEq H] [DecidableEq O] [Nonempty O] [Nonempty D]
    {Z s : Fin 2 → Sq I} {P : Fin 2 → D → Sq I} {E : D → Sq I} {v : Fin 2 → D → ℝ}
    {c : D → ℝ} {Y w : Fin 2 → Sq O} {Q : Fin 2 → J → Sq O}
    {F : J → Sq O} {b : Fin 2 → J → ℝ} {d : J → ℝ} {z : Fin 2 → H → ℂ}

theorem atShare_le (p q : ℝ) : sqrt (jdTagShare p q) ≤ 1 := by
  apply Real.sqrt_le_one.mpr
  unfold jdTagShare
  split
  · exact le_rfl
  · exact min_le_left _ _

theorem atUnit_mul {x y : ℝ} (hx : x ≤ 1) (hy : 0 ≤ y) (hz : y ≤ 1) : x*y ≤ 1 :=
  (mul_le_of_le_one_left hy hx).trans hz

omit [DecidableEq D] in
theorem atJoint {n : ℕ} {t : ℝ} (hZ : ∀ i, IsQuantumState (Z i)) (hY : ∀ i, IsQuantumState (Y i))
    (h : AtAngleTags Z s P E v c) (k : AtAngleTags Y w Q F b d)
    (hz : ∀ i, star (z i) ⬝ᵥ z i = 1)
    (hz' : star (z 0) ⬝ᵥ z 1 = (t:ℂ)) (ht : 0 ≤ t) (f : D → Fin n → J)
    (hc : ∀ g, t*Fintype.card D*c g ≤
      sqrt (jdTagShare ((E g).trace.re*v 0 g/Fintype.card D)
        ((∏ j, (F (f g j)).trace.re*b 0 (f g j))/Fintype.card D)) *
      sqrt (jdTagShare ((E g).trace.re*v 1 g/Fintype.card D)
        ((∏ j, (F (f g j)).trace.re*b 1 (f g j))/Fintype.card D)) *
      ∏ j, d (f g j)) :
    JdTagged (fun i => vecProj (z i) ⊗ₖ Z i) (fcBlock Y n) := by
  classical
  obtain ⟨hm,hq,hn,hpost⟩ := k.returnWords hY f
  have hs (g : D) : t*Fintype.card D*c g ∈ Set.Icc (0:ℝ) 1 := by
    refine ⟨mul_nonneg (by positivity) (h.ha g).pos.le,(hc g).trans ?_⟩
    exact atUnit_mul (atUnit_mul (atShare_le _ _) (sqrt_nonneg _) (atShare_le _ _))
      (hm g).1 (hm g).2
  obtain ⟨hp,hpre⟩ := atForward_tagged Z s z P E v c t hZ h.hs h.hd h.hsZ hz hz'
    h.ha h.hP h.hv h.hpart hs
  exact atLink hs hm (fun i g => div_nonneg (hp i g).1 (by positivity))
    (fun i => atMass (fun g => (hp i g).2)) hq hn hpre hpost hc

end QuantumCommon
