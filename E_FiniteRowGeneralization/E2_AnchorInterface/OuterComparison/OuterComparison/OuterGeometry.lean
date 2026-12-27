import TraceChannel
import Mathlib.Topology.Maps.Proper.Basic

noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory QCert
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator

set_option maxHeartbeats 1400000
variable {J τ : Type} [Fintype J] [DecidableEq J] {A B Q : Sq J}

def outerDomain (Q : Sq J) : Set (Sq J) :=
  {D | D.PosSemidef ∧ D.trace.re ≤ 1 ∧ Q*D*Q = D}

theorem outer_norm_bound (ha : A.PosSemidef) : ‖A‖ ≤ A.trace.re * ‖(1 : Sq J)‖ := by
  have h := CStarAlgebra.norm_le_norm_of_le_of_nonneg
    ((loewnerLE_iff_le _ _).mp (psd_le_trace_re_smul_one ha)) ha.nonneg
  rw [norm_smul,Complex.norm_real,Real.norm_of_nonneg (Complex.nonneg_iff.mp ha.trace_nonneg).1] at h
  exact h

theorem outer_domain_compact (Q : Sq J) : IsCompact (outerDomain Q) := by
  apply (isCompact_closedBall (0 : Sq J) ‖(1 : Sq J)‖).of_isClosed_subset
  · unfold outerDomain
    simp only [Set.ofPred_and, ← Matrix.nonneg_iff_posSemidef]
    apply IsClosed.inter
    · exact isClosed_Ici
    apply IsClosed.inter
    · apply isClosed_le _ continuous_const
      fun_prop
    · apply isClosed_eq _ continuous_id
      fun_prop
  · rintro D ⟨hd,ht,_⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (outer_norm_bound hd).trans (mul_le_of_le_one_left (norm_nonneg _) ht)

theorem outer_distance_norm (ha : IsQuantumState A) (hb : IsQuantumState B) :
    ‖A - B‖ ≤ 2 * ‖(1 : Sq J)‖ * traceDist A B ha.1.1 hb.1.1 := by
  obtain ⟨U,V,hu,hv,e,g,k⟩ := dist_exact ha.1.1 hb.1.1 (ha.2.trans hb.2.symm)
  have h := (norm_sub_le U V).trans (add_le_add (outer_norm_bound hu) (outer_norm_bound hv))
  rw [g,k] at h
  rw [e]
  exact h.trans_eq (by ring)

theorem outer_distance_zero (ha : IsQuantumState A) (hb : IsQuantumState B)
    (h : traceDist A B ha.1.1 hb.1.1 ≤ 0) : A = B := by
  have h' := (outer_distance_norm ha hb).trans (mul_nonpos_of_nonneg_of_nonpos
    (by positivity) h)
  exact sub_eq_zero.mp (norm_le_zero_iff.mp h')

theorem outer_test_iff (ha : IsQuantumState A) (hb : IsQuantumState B) {r : ℝ} :
    traceDist A B ha.1.1 hb.1.1 ≤ r ↔
      ∀ E : Sq J, BinaryEffect E → ((A-B)*E).trace.re ≤ r := by
  constructor
  · intro h E he
    exact (le_abs_self _).trans ((frame_trace_le ha.1.1 hb.1.1 (ha.2.trans hb.2.symm) he).trans h)
  · intro h
    obtain ⟨E,he,_,eq⟩ := frame_trace_optimum ha.1.1 hb.1.1 (ha.2.trans hb.2.symm)
    exact eq.symm.trans_le (h E he)

def outerMix (R : Sq J) (p : ℝ) (D : Sq J) : Sq J :=
  (1 - p * D.trace.re) • R + p • D

def outerThreshold (Q R : Sq J) (Y : τ → Sq J) (p : τ → ℝ) : Set ℝ :=
  {r | 0 ≤ r ∧ ∃ D ∈ outerDomain Q, ∀ i (E : Sq J), BinaryEffect E →
    ((outerMix R (p i) D - Y i) * E).trace.re ≤ r}

theorem outer_threshold_closed (Q R : Sq J) (Y : τ → Sq J) (p : τ → ℝ) :
    IsClosed (outerThreshold Q R Y p) := by
  let : CompactSpace (outerDomain Q) := isCompact_iff_compactSpace.mp (outer_domain_compact Q)
  let S := {v : ℝ × (outerDomain Q) | 0 ≤ v.1 ∧ ∀ i (E : Sq J), BinaryEffect E →
    ((outerMix R (p i) v.2.val - Y i) * E).trace.re ≤ v.1}
  have hs : IsClosed S := by
    unfold S
    simp only [Set.ofPred_and, Set.ofPred_forall]
    refine (isClosed_le continuous_const continuous_fst).inter
      (isClosed_iInter fun i => isClosed_iInter fun E => isClosed_iInter fun _ =>
        isClosed_le ?_ continuous_fst)
    unfold outerMix
    fun_prop
  have e : outerThreshold Q R Y p = Prod.fst '' S := by
    ext r
    constructor
    · rintro ⟨hr,D,hD,h⟩
      exact ⟨(r,⟨D,hD⟩),⟨hr,h⟩,rfl⟩
    · rintro ⟨⟨r,⟨D,hD⟩⟩,⟨hr,h⟩,rfl⟩
      exact ⟨hr,D,hD,h⟩
  rw [e]
  exact isClosedMap_fst_of_compactSpace _ hs

end QuantumCommon
