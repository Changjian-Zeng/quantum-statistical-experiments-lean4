import ProbeEnvelope

noncomputable section
namespace PacketSystems
open Matrix QCert BlockDiagMemory JointGrid QuantumCommon CongruentForms
open OrderFamily Filter Real
open scoped MatrixOrder ComplexOrder Kronecker
set_option maxHeartbeats 1100000
variable {T : Type}
open scoped ENNReal
variable [Fintype T] [DecidableEq T] {X Y : States T} {R : ℝ}

open Set Topology

theorem compact_gap (Z : CompatibleTargets X) :
    (∃ t : ℝ, 1 < t ∧ cutoff X Z.val t) ↔ ∀ g ∈ spectrum X, g Z < 1 := by
  constructor
  · rintro ⟨t,p,h⟩ g hg
    have v := (spectrum_cut Z t).mp h g hg
    by_contra! e
    exact p.not_ge ((le_mul_of_one_le_right (one_pos.trans p).le e).trans v)
  · intro h
    by_cases ne : (spectrum X).Nonempty
    · obtain ⟨g,hg,hm⟩ := (spectrum_compact X).exists_isMaxOn ne (continuous_apply Z).continuousOn
      have v := h g hg
      refine ⟨2-g Z,by linarith,(spectrum_cut Z _).mpr (fun f hf => ?_)⟩
      exact (mul_le_mul_of_nonneg_left (hm hf) (by linarith : 0 ≤ 2-g Z)).trans
        (show (2-g Z)*g Z ≤ 1 by nlinarith [sq_nonneg (1-g Z)])
    exact ⟨2,by norm_num,(spectrum_cut Z _).mpr (fun g hg => (ne ⟨g,hg⟩).elim)⟩

variable [Nonempty T]

theorem compact_strict (Z : CompatibleTargets X) :
    StrictGain X.val.val.val Z.val.val.val.val ↔ ∀ g ∈ spectrum X, g Z < 1 :=
  (probe_strict X Z.val).symm.trans (compact_gap Z)

theorem compact_weak (Z : CompatibleTargets X) :
    AtLeastOne X.val.val.val Z.val.val.val.val ↔ ∀ g ∈ spectrum X, g Z ≤ 1 := by
  rw [← probe_weak,spectrum_cut]
  simp only [one_mul]

theorem compact_optimum (Z : CompatibleTargets X) (fin : rate X Z.val ≠ ⊤) :
    ∃ g ∈ spectrum X, 0 < g Z ∧ rate X Z.val = (ENNReal.ofReal (g Z))⁻¹ ∧
      ∀ f ∈ spectrum X, f Z ≤ g Z := by
  let t := (rate X Z.val).toReal
  have nt : 0 ≤ t := ENNReal.toReal_nonneg
  have cut (u : ℝ) (hu : 0 ≤ u) : (∀ g ∈ spectrum X, u * g Z ≤ 1) ↔ u ≤ t := by
    rw [← spectrum_cut,cutoff,← probe_criterion hu]
    exact ENNReal.ofReal_le_iff_le_toReal fin
  have ne : (spectrum X).Nonempty := by
    by_contra h
    have u := (cut (t+1) (by linarith)).mp fun g hg => (h ⟨g,hg⟩).elim
    linarith
  obtain ⟨g,hg,hm⟩ := (spectrum_compact X).exists_isMaxOn ne (continuous_apply Z).continuousOn
  have pos : 0 < g Z := by
    by_contra! h
    have v := (cut (t+1) (by linarith)).mp fun f hf =>
      (mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ t+1 by linarith)
        ((hm hf).trans h)).trans zero_le_one
    linarith
  have a : t ≤ (g Z)⁻¹ := by
    rw [← one_div,le_div_iff₀ pos]
    exact (cut t nt).mpr le_rfl g hg
  have b : (g Z)⁻¹ ≤ t := (cut _ (inv_pos.mpr pos).le).mp fun f hf =>
    (mul_le_mul_of_nonneg_left (hm hf) (inv_pos.mpr pos).le).trans_eq (inv_mul_cancel₀ pos.ne')
  refine ⟨g,hg,pos,?_,fun f hf => hm hf⟩
  rw [← ENNReal.ofReal_inv_of_pos pos,← le_antisymm a b]
  exact (ENNReal.ofReal_toReal fin).symm

end PacketSystems
