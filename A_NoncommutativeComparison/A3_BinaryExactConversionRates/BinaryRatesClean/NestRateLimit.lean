import NestRateFace
import NestEqualSmooth

noncomputable section
namespace NestTensor
open Matrix QuantumCommon QCert BlockDiagMemory ArcRates Filter Topology
open scoped ENNReal MatrixOrder ComplexOrder Kronecker
open CatalystCenterPetz (asymptoticRateOf)
set_option maxHeartbeats 1800000
variable {I G : Type} [Fintype I] [DecidableEq I] [Fintype G] [DecidableEq G]
    {X : Fin 2 → Sq I} {Y : Fin 2 → Sq G}
open NestCompact NestOrder
variable (hx : ∀ i, IsQuantumState (X i)) (hy : ∀ i, IsQuantumState (Y i))
    {r : ℝ}

variable {f : M → ℝ≥0∞}

theorem limit_le (hf : Gauge R f) (x : M) : limitRead f x ≤ f x :=
  iSup_le fun d => hf.mono (smooth_drop x d)

theorem limit_law (hf : Gauge R f) : Gauge R (limitRead f) := by
  let : Nonempty D := ⟨half⟩
  refine ⟨le_antisymm ((limit_le hf 0).trans hf.empty.le) bot_le,?_,?_⟩
  · intro x y
    apply le_antisymm
    · refine iSup_le fun d => ?_
      obtain ⟨e,l⟩ := smooth_separate x y d
      refine (hf.mono l).trans ?_
      rw [hf.sum]
      exact add_le_add (le_iSup (fun d => f (smooth x d)) e) (le_iSup (fun d => f (smooth y d)) e)
    · unfold limitRead
      rw [ENNReal.iSup_add]
      refine iSup_le fun d => ?_
      rw [ENNReal.add_iSup]
      refine iSup_le fun e => ?_
      obtain ⟨t,q⟩ := smooth_both x y (min d e)
      refine le_iSup_of_le t ?_
      have a := trans q (join (smooth_step x _ _ (min_le_left _ _))
        (smooth_step y _ _ (min_le_right _ _)))
      rw [← hf.sum]
      exact hf.mono a
  · intro x y p
    exact iSup_mono fun d => hf.mono (smooth_mono p d)

theorem limit_on_face (hf : Gauge R f) {y : M} (h : returns y) : limitRead f y = f y := by
  refine le_antisymm (limit_le hf y) ?_
  obtain ⟨c,hc,k⟩ := h
  by_cases top : limitRead f y = ⊤
  · rw [top]; exact le_top
  let b := (limitRead f y).toReal
  have l : 0 ≤ b := ENNReal.toReal_nonneg
  have B : ENNReal.ofReal b = limitRead f y := ENNReal.ofReal_toReal top
  have g (m : ℕ) : (m:ℝ≥0∞) * f y ≤ (↑(c+m:ℕ):ℝ≥0∞) * limitRead f y := by
    obtain ⟨d,e⟩ := k m
    have u := hf.mono e
    rw [hf.many,hf.many] at u
    exact u.trans (mul_le_mul_right (le_iSup (fun e => f (smooth y e)) d) _)
  have fin : f y ≠ ⊤ := by
    have w := g 1
    rw [Nat.cast_one,one_mul] at w
    exact ne_top_of_le_ne_top (ENNReal.mul_ne_top (by simp) top) w
  rw [← B,← ENNReal.ofReal_toReal fin]
  apply ENNReal.ofReal_le_ofReal
  by_contra! z
  have v := sub_pos.mpr z
  obtain ⟨m,w⟩ := exists_nat_gt (b*c/((f y).toReal-b))
  have a := ENNReal.toReal_mono (ENNReal.mul_ne_top (by simp) top) (g m)
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul,ENNReal.toReal_natCast,ENNReal.toReal_natCast] at a
  rw [Nat.cast_add] at a
  change (m:ℝ) * (f y).toReal ≤ (↑c + ↑m) * b at a
  linarith [(div_lt_iff₀ v).mp w]

end NestTensor
#print axioms NestTensor.limit_le
#print axioms NestTensor.limit_law
#print axioms NestTensor.limit_on_face
