import ReflectLabel
import ReadMatrix
import ReadInverse

noncomputable section
namespace CircleRead
open Matrix QCert JointGrid CircleLimits ExteriorPowers SphereCalculus SphereMoments MeasureTheory
open scoped MatrixOrder ComplexOrder
set_option maxHeartbeats 1000000

theorem inverse_conj {D : Type} [Fintype D] [DecidableEq D] {A : Sq D}
    (a : A.PosDef) (x : D → ℂ) :
    inverseForm (A.map star) x = inverseForm A (star x) := by
  change (star x ⬝ᵥ ((Aᴴ)ᵀ)⁻¹ *ᵥ x).re = _
  rw [a.1.eq, ← transpose_nonsing_inv, dotProduct_mulVec, vecMul_transpose,
    dotProduct_comm, inverseForm, star_star]

def reflectPoly {D : Type} (P : D → Polynomial ℂ) (i : D) : Polynomial ℂ :=
  (P i).map (starRingEnd ℂ)

theorem reflect_vec {D : Type} (P : D → Polynomial ℂ) (z : ℂ) :
    vecAt (reflectPoly P) z = star (vecAt P (star z)) := by
  funext i
  have e := Polynomial.eval_map_apply (p := P i) (starRingEnd ℂ) (star z)
  change ((P i).map (starRingEnd ℂ)).eval (star (star z)) = star ((P i).eval (star z)) at e
  rw [star_star] at e
  exact e

variable {L : Type}

theorem energy_reflect (k : PhaseLabel L) (W : Packet L) (P : W.D → Polynomial ℂ) :
    labelEnergy (conjInput W) 0 k.pick P =
      labelEnergy W 0 (reflect k).pick (reflectPoly P) := by
  have em : MeasurableEmbedding (star : (Unit → ℂ) → Unit → ℂ) :=
    (MeasurableEquiv.ofInvolutive star star_star star_directions.measurable).measurableEmbedding
  unfold labelEnergy
  refine Eq.trans ?_ (star_directions.integral_comp em _)
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro w
  change Real.exp 0 * inverseForm ((W.val (k.pick w)).map star) (vecAt P (w ())) =
    Real.exp 0 * inverseForm (W.val (k.pick (star (star w))))
      (vecAt (reflectPoly P) (star (w ())))
  rw [star_star, reflect_vec, star_star, inverse_conj (W.hp _)]

variable [Fintype L]

theorem low_reflect (k : PhaseLabel L) (W : Packet L) (x : W.D → ℂ) :
    low k (conjInput W) x = low (reflect k) W (star x) := by
  apply le_antisymm
  · apply (low_glb (reflect k) W (star x)).2
    rintro _ ⟨P, h, rfl⟩
    have u : vecAt (reflectPoly P) 0 = x := by
      rw [reflect_vec, star_zero, h, star_star]
    have e := energy_reflect k W (reflectPoly P)
    have twice : reflectPoly (reflectPoly P) = P := by
      funext i
      ext j
      simp only [reflectPoly, Polynomial.coeff_map]
      exact star_star _
    rw [twice] at e
    exact (low_glb k (conjInput W) x).1 ⟨reflectPoly P, u, e⟩
  · apply (low_glb k (conjInput W) x).2
    rintro _ ⟨P, h, rfl⟩
    have u : vecAt (reflectPoly P) 0 = star x := by
      rw [reflect_vec, star_zero, h]
      rfl
    exact (low_glb (reflect k) W (star x)).1 ⟨reflectPoly P, u, (energy_reflect k W P).symm⟩

theorem read_reflect (k : PhaseLabel L) (W : Packet L) :
    readOp k (conjInput W) = (readOp (reflect k) W).map star := by
  have p : ((readOp (reflect k) W).map star).PosDef := by
    change ((readOp (reflect k) W)ᴴ)ᵀ.PosDef
    rw [(read_pos _ _).1.eq]
    exact (read_pos _ _).transpose
  refine inverse_unique (D := W.D) (read_pos k (conjInput W)) p ?_
  intro x
  exact ((read_value k (conjInput W) x).trans (low_reflect k W x)).trans
    ((inverse_conj (read_pos (reflect k) W) x).trans (read_value (reflect k) W (star x))).symm

end CircleRead

#print axioms CircleRead.inverse_conj
#print axioms CircleRead.reflectPoly
#print axioms CircleRead.reflect_vec
#print axioms CircleRead.energy_reflect
#print axioms CircleRead.low_reflect
#print axioms CircleRead.read_reflect
