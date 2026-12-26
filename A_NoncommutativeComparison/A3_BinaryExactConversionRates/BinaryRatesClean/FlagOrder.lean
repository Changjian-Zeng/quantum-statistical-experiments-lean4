import WeightScale
import CancelSum
import FlagChannel

noncomputable section
namespace JointLift
open Matrix QuantumCommon QCert BlockDiagMemory Real RegularBridge JointGrid WindowBridge Filter
open scoped MatrixOrder ComplexOrder Kronecker Topology
set_option maxHeartbeats 1600000

variable {I D F O : Type} [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D]
    [Fintype F] [DecidableEq F] [Fintype O] [DecidableEq O]

variable {a b s : ℝ}

theorem full_fork (ha : 0 < a) (hb : 0 < b) (hab : a+b=1)
    (hu : s < 1) (X : Sq D) :
    Full (forkChannel D ha.le hb.le hab) X
      (fromBlocks (weight a s X) 0 0 (weight b s X)) s 0 := by
  apply (test_iff hu).mpr
  intro I _ _ T ht
  rw [fork_amp_apply,input_form (ht.smul ha.le) (ht.smul hb.le),
    statistic_fork ha hu X ht,statistic_fork hb hu X ht,← add_mul,hab,one_mul]
  exact ⟨fun _ => le_rfl,fun _ => le_rfl⟩

theorem fold_bound (ha : 0 < a) (hb : 0 < b) (hab : a+b=1) (hu : s < 1)
    (X : Sq D) {T Z : Sq (I × D)} (ht : T.PosSemidef) (hz : Z.PosSemidef) :
    Signed s (statistic s X (T+Z))
      (statistic s (weight a s X) T + statistic s (weight b s X) Z) := by
  let A := (1:Sq I) ⊗ₖ X
  have h := powSum_mix ((ht.mul_mul_conjTranspose_same A).smul (inv_pos.mpr ha).le)
    ((hz.mul_mul_conjTranspose_same A).smul (inv_pos.mpr hb).le) ha.le hb.le hab hu
  rw [smul_inv_smul₀ ha.ne',smul_inv_smul₀ hb.ne'] at h
  rw [statistic_scale ha hu X ht,statistic_scale hb hu X hz,statistic,
    Matrix.mul_add,Matrix.add_mul]
  exact h

theorem full_fold (ha : 0 < a) (hb : 0 < b) (hab : a+b=1)
    (hu : s < 1) (X : Sq D) :
    Full (foldChannel D) (fromBlocks (weight a s X) 0 0 (weight b s X)) X s 0 := by
  apply (test_iff hu).mpr
  intro I _ _ T ht
  rw [fold_amp]
  have sub := ht.submatrix (Equiv.prodSumDistrib I D D).symm
  exact (fold_bound ha hb hab hu X (sub.submatrix Sum.inl) (sub.submatrix Sum.inr)).trans
    (output_form ht hu)

omit [Fintype D] [DecidableEq D] in
theorem normalized_scales (ha : 0 < a) (hb : 0 < b) (s : ℝ) (X : Sq D) :
    weight (a/(a+b)) s (weight (a+b) s X) = weight a s X ∧
      weight (b/(a+b)) s (weight (a+b) s X) = weight b s X := by
  have h := add_pos ha hb
  rw [weight_mul (div_pos ha h) h,weight_mul (div_pos hb h) h,
    div_mul_cancel₀ _ h.ne',div_mul_cancel₀ _ h.ne']
  exact ⟨rfl,rfl⟩

theorem scale_add (ha : 0 < a) (hb : 0 < b) :
    ∃ (Φ : CPTPMap D (D ⊕ D)) (Ψ : CPTPMap (D ⊕ D) D),
    ∀ (s : ℝ), s < 1 → ∀ (X : Sq D),
      Full Φ (weight (a+b) s X) (fromBlocks (weight a s X) 0 0 (weight b s X)) s 0 ∧
      Full Ψ (fromBlocks (weight a s X) 0 0 (weight b s X)) (weight (a+b) s X) s 0 := by
  have h := add_pos ha hb
  have u := div_pos ha h
  have v := div_pos hb h
  have t : a/(a+b) + b/(a+b) = 1 := by rw [← add_div,div_self h.ne']
  refine ⟨forkChannel D u.le v.le t,foldChannel D,fun s hu X => ?_⟩
  obtain ⟨l,r⟩ := normalized_scales ha hb s X
  rw [← l,← r]
  exact ⟨full_fork u v t hu _,full_fold u v t hu _⟩

end JointLift
#print axioms JointLift.full_fork
#print axioms JointLift.fold_bound
#print axioms JointLift.full_fold
#print axioms JointLift.normalized_scales
#print axioms JointLift.scale_add
