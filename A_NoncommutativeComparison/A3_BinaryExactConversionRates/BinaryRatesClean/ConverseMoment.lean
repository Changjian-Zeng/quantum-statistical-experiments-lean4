import TensorOrder
import RankMoment

noncomputable section
namespace CircleLimits
open Matrix QCert QuantumCommon BlockDiagMemory CongruentForms ExteriorPowers
open scoped MatrixOrder ComplexOrder

theorem converse_moment {L D : Type} [Fintype D] [DecidableEq D] [Fintype L]
    {I : Type*} {A : I → Sq D} {x : D → ℂ} {G : L → Sq D} {c : L → ℝ} {a z : ℝ}
    (pos : ∀ i, (A i).PosDef) (g : ∀ i, (G i).PosDef) (ha : 0 < a)
    (unit : star x ⬝ᵥ x = 1)
    (limit : z ∈ closure (Set.range (fun i => inverseForm (A i) x))) (le : a*z ≤ 1)
    (test : ∀ i m j, component (A i) m j ≤ weightFactor c (fun l => component (G l) m j)) :
    AllDegrees c G x a := by
  intro m _ j
  let B := weightFactor c (fun l => component (G l) m j)
  have b : 0 ≤ B := by
    apply Finset.prod_nonneg
    intro l _
    apply Real.rpow_nonneg
    exact (Complex.nonneg_iff.mp
      ((tensorPowerMat_posDef (g l) m).posSemidef.dotProduct_mulVec_nonneg j)).1
  let S := {u : ℝ | 0 ≤ u ∧ amplitude x m j ≤ u^m * B}
  have closed : IsClosed S :=
    (isClosed_le continuous_const continuous_id).inter
      (isClosed_le continuous_const ((continuous_id.pow m).mul continuous_const))
  have subset : Set.range (fun i => inverseForm (A i) x) ⊆ S := by
    rintro _ ⟨i, rfl⟩
    have p := (inverse_pos (pos i) unit).le
    have d := (inverse_order (pos i) x p).mpr le_rfl
    have q := order_component (Matrix.posSemidef_vecMulVec_self_star x) d m j
    rw [rank_moment, scale_component] at q
    exact ⟨p, q.trans (mul_le_mul_of_nonneg_left (test i m j) (pow_nonneg p m))⟩
  obtain ⟨p, q⟩ := closure_minimal subset closed limit
  calc
    _ ≤ a^m * (z^m * B) := mul_le_mul_of_nonneg_left q (pow_nonneg ha.le m)
    _ = (a*z)^m * B := by rw [mul_pow, mul_assoc]
    _ ≤ 1^m * B := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (mul_nonneg ha.le p) le m) b
    _ = B := by rw [one_pow, one_mul]

end CircleLimits

#print axioms CircleLimits.converse_moment
