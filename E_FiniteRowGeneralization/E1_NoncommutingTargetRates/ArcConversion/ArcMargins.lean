import ArcThreshold
import TablePeak
import PeakClosure
import EqualLabelProbe

noncomputable section
namespace PacketSystems
open Matrix QCert BlockDiagMemory JointGrid QuantumCommon CongruentForms
open OrderFamily Filter Real
open scoped MatrixOrder ComplexOrder Kronecker
set_option maxHeartbeats 1100000
variable {T : Type}
open scoped ENNReal
variable [Fintype T] [DecidableEq T] {X Y : States T} {R : ℝ}

variable [Nonempty T]

omit [Nonempty T] in
theorem peak_of_probes (h : cutoff X Y R) (hr : 0 ≤ R) : peak_tests X Y R := by
  apply peak_of_equal _ (cutoff_iff.mp h).2 hr
  intro U V b c g u p hb hs
  let : Nonempty U.val.val.D := U.val.property
  let : Nonempty V.val.val.D := V.val.property
  exact peak_equal u p hb hs

theorem stable_of_probes
    (e : ∀ U V : States T, lowerTables U.val.val V.val.val 1 → tangent_tests U V 1)
    (h : cutoff X Y R) (hr : 0 ≤ R) :
    ∀ f : States T → ℝ, Stable X f → R * f Y ≤ f X := by
  obtain ⟨lo,up⟩ := cutoff_iff.mp h
  exact comparison_of_extensions lo up (tangent_of_equal e lo hr) (peak_of_probes h hr)

theorem margin_of_probes
    (e : ∀ U V : States T, lowerTables U.val.val V.val.val 1 → tangent_tests U V 1)
    (hr : 0 ≤ R) :
    ENNReal.ofReal R ≤ rate X Y ↔ cutoff X Y R := by
  rcases hr.eq_or_lt with z|g
  · subst R
    exact iff_of_true (by simp) (fun p => by rw [zero_mul];exact p.nonneg _)
  constructor
  · intro v
    have a : Respects X Y := by
      by_contra h
      rw [incompatible_rate h] at v
      exact (ENNReal.ofReal_pos.mpr g).not_ge v
    exact necessary_cutoff a g.le v
  · intro h
    exact (stable_cutoff (lower_respects (cutoff_iff.mp h).1 g)).mpr (stable_of_probes e h g.le)

theorem identify_arcs
    (e : ∀ U V : States T, lowerTables U.val.val V.val.val 1 → tangent_tests U V 1)
    (X Y : States T) :
    rate X Y = arcInf X Y ∧ (cutoff X Y 1 ↔ Weak X Y) ∧
      ((∃ t : ℝ, 1 < t ∧ cutoff X Y t) ↔ Strong X Y) := by
  refine ⟨real_sections fun t ht => (margin_of_probes e ht).trans arcInf_iff.symm,
    ⟨fun h => ?_,fun h => ?_⟩,⟨?_,necessary_gap⟩⟩
  · exact weak_of_lower_cut (lower_respects_unit (cutoff_iff.mp h).1)
      ((margin_of_probes e zero_le_one).mpr h)
  · refine cutoff_iff.mpr (table_directions h.1 zero_le_one ?_)
    intro f hf
    rw [one_mul,hf.unit]
    exact h.2 ⟨f,hf,trichotomy hf⟩
  · rintro ⟨t,ht,h⟩
    exact strong_of_lower_cut (lower_respects (cutoff_iff.mp h).1 (one_pos.trans ht)) ht
      ((margin_of_probes e (one_pos.trans ht).le).mpr h)

end PacketSystems
