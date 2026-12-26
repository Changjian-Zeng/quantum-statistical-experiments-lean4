import GaugePrep
import PointOrder

noncomputable section
namespace JointGrid
open RegularBridge WindowBridge Matrix QuantumCommon QCert Real BlockDiagMemory
open scoped MatrixOrder ComplexOrder Kronecker
set_option maxHeartbeats 1500000

variable {D J : Type} [Fintype D] [DecidableEq D] [Fintype J] [DecidableEq J] {s : ℝ}

theorem prep_pos {S : J → Sq J} {d : J → ℝ} (p : ProjectionFamily S)
    (hd : ∀ j, 0 < d j) (s : ℝ) (j : J) :
    let Z := binEval S (fun i => d i ^ (-s/2))
    0 < ((Zᴴ*Z) j j).re := by
  intro Z
  have ne : Z *ᵥ Pi.single j (1:ℂ) ≠ 0 := by
    intro hz
    have e : (Zᴴ * binEval S (fun i => d i ^ s) * Z) *ᵥ Pi.single j (1:ℂ) =
        (1:Sq J) *ᵥ Pi.single j (1:ℂ) :=
      congrArg (fun U : Sq J => U *ᵥ Pi.single j (1:ℂ)) (cancel_spectral p hd s)
    rw [← Matrix.mulVec_mulVec,hz,Matrix.mulVec_zero,Matrix.one_mulVec] at e
    have := congrFun e j
    simp at this
  have h : 0 < jdGramSize (Z *ᵥ Pi.single j (1:ℂ)) :=
    norm_pos_iff.mpr fun e => ne ((WithLp.toLp_eq_zero 2).mp e)
  have e : ((Zᴴ*Z) j j).re = jdGramSize (Z *ᵥ Pi.single j (1:ℂ))^2 := by
    rw [← jdGram_size_sq,← jdGram_pull]
    simp [Matrix.mulVec,dotProduct,Pi.single_apply]
  rw [e]
  exact pow_pos h _

theorem prep_point {Z : Sq J} (j : J) (ha : 0 < ((Zᴴ*Z) j j).re)
    (hu : s < 1) (ne : s ≠ 0) (X : Sq D) :
    Point (prep D j) X (X ⊗ₖ Z) s (log ((Zᴴ*Z) j j).re / s) := by
  intro T ht
  rw [gauge_prep X Z j ha ht hu, neg_mul,mul_div_cancel₀ _ ne,exp_neg,exp_log ha,
      inv_mul_cancel_left₀ ha.ne']
  exact ⟨fun _ => le_rfl,fun _ => le_rfl⟩

end JointGrid
#print axioms JointGrid.prep_pos
#print axioms JointGrid.prep_point
