import NestEqualLower
import WeakExpansion

noncomputable section
namespace NestTensor
open Matrix QuantumCommon QCert BlockDiagMemory ArcRates Filter Topology
open scoped ENNReal MatrixOrder ComplexOrder Kronecker
set_option maxHeartbeats 1800000

open NestCompact NestOrder

variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    {f : M → ℝ≥0∞}

omit [DecidableEq J] in
theorem row_image {A : Sq I} (ha : IsQuantumState A) {V : Matrix J I ℂ}
    (v : Vᴴ * V = 1) : IsQuantumState (V*A*Vᴴ) := by
  refine ⟨ha.1.mul_mul_conjTranspose_same V,?_⟩
  rw [trace_mul_cycle V A Vᴴ,v,Matrix.one_mul,ha.2]

def LowerLift (f : M → ℝ≥0∞) : Prop :=
  ∀ (I : Type) [Fintype I] [DecidableEq I] (X : Fin 2 → Sq I)
    (hx : ∀ i, IsQuantumState (X i)) (t : ℝ≥0∞), t < f (pack hx) →
      ∃ ε : ℝ, 0 < ε ∧ ∀ (J : Type) [Fintype J] [DecidableEq J] (V : Matrix J I ℂ)
        (v : Vᴴ * V = 1) (A : Sq J) (ha : IsQuantumState A),
          traceNear A (V*X 0*Vᴴ) ε → t < f (pack (binary_state ha (row_image (hx 1) v)))

theorem lower_iff_lift (hf : Gauge R f) : LowerRow f ↔ LowerLift f := by
  constructor
  · intro l I _ _ X hx t h
    obtain ⟨d,p⟩ := lt_iSup_iff.mp (h.trans_le (lower_le l (pack hx)))
    obtain ⟨ε,b,u⟩ := corrects_lift (hx 0) (hx 1) d.property
    refine ⟨ε,b,fun J _ _ V v A ha q => ?_⟩
    have r : R (pack (binary_state ha (row_image (hx 1) v))) (smooth (pack hx) d) :=
      u J V v A ha q
    exact p.trans_le (hf.mono r)
  · intro l
    have e : f = limitRead f := by
      funext x
      refine le_antisymm ?_ ((lower_greatest hf).1.2 x)
      obtain ⟨a,rfl⟩ := place_surj x
      by_contra! h
      obtain ⟨ε,b,u⟩ := l a.D a.val a.state _ h
      obtain ⟨d,p,q⟩ := exists_between (lt_min zero_lt_one (half_pos b))
      have y : d ∈ Set.Ioo (0:ℝ) 1 := ⟨p,q.trans_le (min_le_left _ _)⟩
      have w := q.trans_le (min_le_right _ _)
      have v := u a.D 1 (by simp) _ (firstMix_state (a.state 0) (a.state 1) y)
        (by rw [Matrix.one_mul,conjTranspose_one,Matrix.mul_one]
            exact traceNear_mix (a.state 0) (a.state 1) p.le (by linarith))
      simp only [Matrix.one_mul,conjTranspose_one,Matrix.mul_one] at v
      exact v.not_ge (le_iSup (fun s => f (smooth (place a) s)) ⟨d,y⟩)
    exact e.symm ▸ limit_lower hf

end NestTensor
#print axioms NestTensor.row_image
#print axioms NestTensor.LowerLift
#print axioms NestTensor.lower_iff_lift
