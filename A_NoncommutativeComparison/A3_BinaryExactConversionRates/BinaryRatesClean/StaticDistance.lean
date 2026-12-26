import StaticMinimum
import MassPair

noncomputable section
namespace SphereMoments
open Matrix QCert JointGrid CongruentForms ExteriorPowers CircleLimits
open MeasureTheory Filter Topology Set Metric WithLp
open scoped MatrixOrder ComplexOrder ENNReal NNReal BigOperators
set_option maxHeartbeats 1800000

variable {D : Type} [Fintype D]

open RayForms
open scoped Matrix.Norms.L2Operator
variable [DecidableEq D]

variable {x : D → ℂ} {B : (D → ℂ) → ℝ} {m : ℕ}

variable [Nonempty D]

omit [Nonempty D] in
theorem sym_neg {k} (h : symmetricWord D m k) : symmetricWord D m (-k) := by
  obtain ⟨v,rfl⟩ := h
  exact ⟨-v, (mulVec_neg _ _).symm⟩

theorem static_distance (b : Continuous B) (p : ∀ z, star z ⬝ᵥ z = 1 → 0 < B z)
    (x : D → ℂ) (m : ℕ) :
    StaticBound B x m ↔ ∀ j, symmetricWord D m j → ∃ k, symmetricWord D m k ∧
      mass B m (driftEval x m j - wordEval m k) ≤ ∫ z, bendValue B x m j z ∂directions D := by
  constructor
  · intro a j hj
    obtain ⟨k,hk,e⟩ := a j hj
    refine ⟨-k,sym_neg hk,sub_nonpos.mp ?_⟩
    rwa [← zero_distance b p, neg_neg]
  · intro a j hj
    obtain ⟨k,hk,e⟩ := a j hj
    exact ⟨-k,sym_neg hk,(zero_distance b p x m j k).trans_le (sub_nonpos.mpr e)⟩

theorem static_approx (b : Continuous B) (p : ∀ z, star z ⬝ᵥ z = 1 → 0 < B z)
    (u : star x ⬝ᵥ x = 1) (hm : 0 < m)
    (a : ∀ j, symmetricWord D m j → ∀ ε : ℝ, 0 < ε → ∃ k, symmetricWord D m k ∧
      mass B m (driftEval x m j - wordEval m k) ≤
        (∫ z, bendValue B x m j z ∂directions D) + ε) : StaticBound B x m := by
  intro j hj
  obtain ⟨k,hk,r⟩ := static_minimum b p u hm hj
  refine ⟨k,hk,?_⟩
  apply le_of_forall_pos_le_add
  intro ε h
  obtain ⟨l,hl,e⟩ := a j hj ε h
  refine (r _ (sym_neg hl)).trans ?_
  rw [zero_distance b p,zero_add]
  linarith

end SphereMoments
#print axioms SphereMoments.sym_neg
#print axioms SphereMoments.static_distance
#print axioms SphereMoments.static_approx
