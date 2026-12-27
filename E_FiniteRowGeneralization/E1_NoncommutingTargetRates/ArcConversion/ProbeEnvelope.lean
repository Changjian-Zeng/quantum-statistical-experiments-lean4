import PacketArcThreshold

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

abbrev CompatibleTargets (X : States T) := {Z : States T // Respects X Z}

def unitReadings (X : States T) : Set (CompatibleTargets X → ℝ) :=
  {g | ∃ p : Probe T, 0 < p.eval X ∧ ∀ Z, g Z = p.eval Z.val / p.eval X}

def spectrum (X : States T) : Set (CompatibleTargets X → ℝ) := closure (unitReadings X)

theorem probe_bound (e : Respects X Y) :
    ∃ k : ℝ, 0 < k ∧ ∀ p : Probe T, p.eval Y ≤ k * p.eval X := by
  let : Nonempty Y.val.val.D := Y.val.property
  obtain ⟨n,hn,u⟩ := faithful_preparation (states_valid X) (states_faithful Y) e
  have a : reaches (mass Y) (mass (many X n)) := (reaches_state _ _).mpr u
  have g : 0 < (n:ℝ) := by exact_mod_cast hn
  have b : cutoff X Y (1/n) := by
    refine cutoff_iff.mpr (table_directions e (one_div_pos.mpr g).le ?_)
    intro f h
    have m := h.mono _ _ a
    rw [h.many_value] at m
    rwa [one_div,inv_mul_le_iff₀ g]
  refine ⟨n,g,fun p => ?_⟩
  have c := b p
  rwa [one_div,inv_mul_le_iff₀ g] at c

theorem spectrum_compact (X : States T) : IsCompact (spectrum X) := by
  choose k _ bound using fun Z : CompatibleTargets X => probe_bound Z.property
  have box : IsCompact (Set.univ.pi (fun Z : CompatibleTargets X => Set.Icc 0 (k Z))) :=
    isCompact_univ_pi fun _ => isCompact_Icc
  refine box.of_isClosed_subset isClosed_closure (closure_minimal ?_ box.isClosed)
  rintro g ⟨p,hp,e⟩ Z _
  rw [e]
  exact ⟨div_nonneg (p.nonneg _) hp.le,(div_le_iff₀ hp).mpr (bound Z p)⟩

theorem spectrum_cut (Z : CompatibleTargets X) (t : ℝ) :
    cutoff X Z.val t ↔ ∀ g ∈ spectrum X, t * g Z ≤ 1 := by
  constructor
  · intro h
    have c : IsClosed {g : CompatibleTargets X → ℝ | t * g Z ≤ 1} :=
      isClosed_le (continuous_const.mul (continuous_apply Z)) continuous_const
    refine closure_minimal ?_ c
    rintro g ⟨p,hp,e⟩
    change t * g Z ≤ 1
    rw [e,← mul_div_assoc,div_le_iff₀ hp,one_mul]
    exact h p
  · intro h p
    rcases (p.nonneg X).eq_or_lt with z|hp
    · obtain ⟨k,_,w⟩ := probe_bound Z.property
      have e := w p
      rw [← z,mul_zero] at e
      rw [le_antisymm e (p.nonneg _),mul_zero,← z]
    have a := h (fun U => p.eval U.val / p.eval X)
      (subset_closure (show (fun U : CompatibleTargets X => p.eval U.val / p.eval X) ∈
        unitReadings X from ⟨p,hp,fun _ => rfl⟩))
    rwa [← mul_div_assoc,div_le_iff₀ hp,one_mul] at a

end PacketSystems
