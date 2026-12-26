import QuantumCommon.SignedUniversalUnary
import QuantumCommon.SpanPad
import QuantumCommon.SpanPhysical

/-! Finite output dimensions and the native ordinary positive-rate formulation. -/
namespace QuantumCommon
open Matrix BlockDiagMemory CatalystCenterPetz
variable {τ ι ο ο' : Type} [Fintype ι] [DecidableEq ι] [Fintype ο] [DecidableEq ο]
    [Fintype ο'] [DecidableEq ο'] [Nonempty ο]
    {X : τ → Matrix ι ι ℂ} {Y : τ → Matrix ο ο ℂ}

theorem prepared_output_pad (f : ο ↪ ο') :
    Prepared X (fun i => padState f (Y i)) ↔ Prepared X Y := by
  obtain ⟨Ψ,hΨ⟩ := pad_channel f
  obtain ⟨Δ,hΔ⟩ := pad_recovery f
  constructor
  · rintro ⟨n,hn,he⟩
    exact ⟨n,hn,exact_trans he ⟨Δ,fun _ => hΔ _⟩⟩
  · rintro ⟨n,hn,he⟩
    exact ⟨n,hn,exact_trans he ⟨Ψ,fun _ => hΨ _⟩⟩

theorem edge_dimension (τ : Type) [Fintype τ] :
    Fintype.card (EdgeCoords τ) = 4 ^ Fintype.card τ := by
  rw [Fintype.card_prod,Fintype.card_set,← mul_pow]
  rfl

variable {h a b k : ℕ} {P : Experiment h a} {Q : Experiment h b}

def FixedSourceRateTest (P : Experiment h a) (k : ℕ) : Prop :=
  ∀ {b : ℕ}, 0 < b → ∀ Q : Experiment h b, IsValidExperiment Q →
    (∀ T : Finset (Fin h), T.card ≤ k → 0 < subsetAsymptoticRate T P Q) →
      0 < unassistedAsymptoticRate P Q

theorem local_rate_iff (hp : IsValidExperiment P) (hq : IsValidExperiment Q) :
    (∀ T : Finset (Fin h), T.card ≤ k → 0 < subsetAsymptoticRate T P Q) ↔
      ∀ L : Set (Fin h), L.ncard ≤ k →
        Prepared (fun i : ↥L => P i) (fun i : ↥L => Q i) := by
  classical
  constructor
  · intro H S hs
    have ht := (subset_positive_prepared_iff hp hq S.toFinset).mp
      (H _ (by rw [← Set.ncard_coe_finset, Set.coe_toFinset]; exact hs))
    obtain ⟨n,hn,Φ,hΦ⟩ := ht
    exact ⟨n,hn,Φ,fun i => hΦ ⟨i.val, Set.mem_toFinset.mpr i.property⟩⟩
  · intro g T ht
    apply (subset_positive_prepared_iff hp hq T).mpr
    exact g (↑T) (by simpa using ht)

/-- One experiment of dimension 4^h captures all failures of the k-row
criterion at once, including the two degenerate tests k = 0 and k = 1. -/
theorem edge_rate_target (hp : IsValidExperiment P) (k : ℕ) :
    ∃ Q : Experiment h (4^h), IsValidExperiment Q ∧
      (∀ T : Finset (Fin h), T.card ≤ k → 0 < subsetAsymptoticRate T P Q) ∧
      (0 < unassistedAsymptoticRate P Q ↔ SourceCriterion P k) := by
  classical
  obtain ⟨Y,hy,hl,he⟩ := edge_target_all ((center_valid_iff P).mp hp) k
  let e : EdgeCoords (Fin h) ↪ Fin (4^h) :=
    (Fintype.equivFinOfCardEq (by rw [edge_dimension,Fintype.card_fin])).toEmbedding
  let Q : Experiment h (4^h) := fun i => padState e (Y i)
  have hq : IsValidExperiment Q := (center_valid_iff Q).mpr fun i => pad_state_valid e (hy i)
  refine ⟨Q,hq,(local_rate_iff hp hq).mpr ?_,?_⟩
  · intro L hn
    exact (prepared_output_pad (X := fun i : ↥L => P i)
      (Y := fun i : ↥L => Y i) e).mpr (hl L hn)
  · rw [ordinary_positive_iff hp hq]
    exact (prepared_output_pad (X := P) (Y := Y) e).trans he

theorem fixed_source_rate_iff (hp : IsValidExperiment P) (k : ℕ) :
    FixedSourceRateTest P k ↔ SourceCriterion P k := by
  constructor
  · intro H
    obtain ⟨Q,hq,hl,he⟩ := edge_rate_target hp k
    exact he.mp (H (by positivity) Q hq hl)
  · intro hc b hb Q hq hl
    have : NeZero b := ⟨hb.ne'⟩
    rw [ordinary_positive_iff hp hq]
    exact ((universal_source_all_iff ((center_valid_iff P).mp hp) k).mpr hc)
      Q ((center_valid_iff Q).mp hq) ((local_rate_iff hp hq).mp hl)

theorem fixed_source_failure_iff (hp : IsValidExperiment P) (k : ℕ) :
    ¬ FixedSourceRateTest P k ↔ ∃ Q : Experiment h (4^h), IsValidExperiment Q ∧
      (∀ T : Finset (Fin h), T.card ≤ k → 0 < subsetAsymptoticRate T P Q) ∧
      unassistedAsymptoticRate P Q = 0 := by
  constructor
  · intro hn
    obtain ⟨Q,hq,hl,he⟩ := edge_rate_target hp k
    exact ⟨Q,hq,hl,le_antisymm (le_of_not_gt fun h =>
      hn ((fixed_source_rate_iff hp k).mpr (he.mp h))) bot_le⟩
  · rintro ⟨Q,hq,hl,he⟩ H
    exact (H (by positivity) Q hq hl).ne he.symm

theorem fixed_source_at_most_one (hp : IsValidExperiment P) (hh : h ≤ 1) (k : ℕ) :
    FixedSourceRateTest P k := by
  have ho : OrthogonalRows P := by
    intro i j _
    exact Fin.ext (by omega)
  intro b hb Q hq _
  have : NeZero b := ⟨hb.ne'⟩
  rw [ordinary_positive_iff hp hq]
  exact prepared_of_orthogonal ((center_valid_iff P).mp hp) ((center_valid_iff Q).mp hq) ho

end QuantumCommon
