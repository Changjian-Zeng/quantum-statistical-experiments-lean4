import MixedData
import ShearDen

noncomputable section

namespace SphereCalculus

open Matrix SphereMoments MeasureTheory

set_option maxHeartbeats 1400000

variable {D : Type} [Fintype D] {g : (D → ℂ) → ℝ} {x y : D → ℂ}

theorem pack_cont (c : Continuous g) (h : FramePair x y) (n : ℕ) (t : ℝ)
    (w : Unit → ℂ) (z : D → ℂ) (hw : star w ⬝ᵥ w = 1) (hz : star z ⬝ᵥ z = 1) :
    ContinuousAt (Function.uncurry (pack x y n g)) (t, w, z) := by
  have p := den_pos h hw hz t
  unfold Function.uncurry pack profile
  unfold den axisCoord coeffR angle dotProduct
  fun_prop (disch := first | exact p.ne' | exact pow_ne_zero _ p.ne')

theorem one_cont (c : Continuous g) (h : FramePair x y) (n : ℕ) (t : ℝ)
    (w : Unit → ℂ) (z : D → ℂ) (hw : star w ⬝ᵥ w = 1) (hz : star z ⬝ᵥ z = 1) :
    ContinuousAt (Function.uncurry (packOne x y n g)) (t, w, z) := by
  have p := den_pos h hw hz t
  unfold Function.uncurry packOne profileOne
  unfold den axisCoord coeffR angle dotProduct
  fun_prop (disch := first | exact p.ne' | exact pow_ne_zero _ p.ne')

theorem two_cont (c : Continuous g) (h : FramePair x y) (n : ℕ) (t : ℝ)
    (w : Unit → ℂ) (z : D → ℂ) (hw : star w ⬝ᵥ w = 1) (hz : star z ⬝ᵥ z = 1) :
    ContinuousAt (Function.uncurry (packTwo x y n g)) (t, w, z) := by
  have p := den_pos h hw hz t
  unfold Function.uncurry packTwo profileTwo
  unfold den axisCoord coeffR angle dotProduct
  fun_prop (disch := first | exact p.ne' | exact pow_ne_zero _ p.ne')

variable [Nonempty D]

theorem pack_deriv (c : Continuous g) (h : FramePair x y) (n : ℕ) (t : ℝ) :
    HasDerivAt (fun s => ∫ u, pack x y n g s u ∂mixMeasure D)
      (∫ u, packOne x y n g t u ∂mixMeasure D) t := by
  apply mix_deriv (pack_cont c h n) (one_cont c h n)
  intro r w z hw hz
  exact (profile_deriv (n + Fintype.card D) (g z) _ _ r (den_pos h hw hz r)).const_mul
    (axisCoord x z ^ n)

theorem pack_second (c : Continuous g) (h : FramePair x y) (n : ℕ) (t : ℝ) :
    HasDerivAt (fun s => ∫ u, packOne x y n g s u ∂mixMeasure D)
      (∫ u, packTwo x y n g t u ∂mixMeasure D) t := by
  apply mix_deriv (one_cont c h n) (two_cont c h n)
  intro r w z hw hz
  exact (profile_second (n + Fintype.card D) (g z) _ _ r (den_pos h hw hz r)).const_mul
    (axisCoord x z ^ n)

end SphereCalculus

#print axioms SphereCalculus.pack_cont
#print axioms SphereCalculus.one_cont
#print axioms SphereCalculus.two_cont
#print axioms SphereCalculus.pack_deriv
#print axioms SphereCalculus.pack_second
