import QuantumCommon.Reuse

/-! Selecting a catalyst once per rate or once per block:
the upper bounds coincide. This does not commute the endpoint quantifiers. -/
namespace QuantumCommon
open Matrix BlockDiagMemory

variable {σ : Type} (F : σ → ℕ → ℕ → Prop)

def varyingBlocks (n m : ℕ) := ∃ i, F i n m

def oneChoiceRates : Set ℝ := {r | ∃ i, r ∈ eventualRates (F i)}

/-- A single positive-length witness identifies a choice usable at all
strictly lower nonnegative rates. No closure under changing the choice. -/
theorem choice_upper_eq (hs : ∀ i, BlockStable (F i)) :
    upperBounds (blockSlopes (varyingBlocks F)) = upperBounds (oneChoiceRates F) := by
  ext b
  constructor
  · rintro hb r ⟨i,hr⟩
    have h : b ∈ upperBounds (blockSlopes (F i)) := by
      rintro _ ⟨n,m,hn,hm,rfl⟩
      exact hb ⟨n,m,hn,⟨i,hm⟩,rfl⟩
    rw [block_upper_eq (hs i)] at h
    exact h hr
  · rintro hb _ ⟨n,m,hn,⟨i,hm⟩,rfl⟩
    have h : b ∈ upperBounds (eventualRates (F i)) := fun r hr => hb ⟨i,hr⟩
    rw [← block_upper_eq (hs i)] at h
    exact h ⟨n,m,hn,hm,rfl⟩

theorem choice_eventual_eq (hs : ∀ i, BlockStable (F i)) :
    upperBounds (eventualRates (varyingBlocks F)) = upperBounds (oneChoiceRates F) := by
  ext b
  constructor
  · rintro hb r ⟨i,hr,N,hN⟩
    exact hb ⟨hr,N,fun n hn => ⟨i,hN n hn⟩⟩
  · intro hb r hr
    rw [← choice_upper_eq F hs] at hb
    exact eventual_le_block_bound hb hr.2

theorem one_choice_below (hs : ∀ i, BlockStable (F i)) {r a : ℝ}
    (ha : IsLUB (blockSlopes (varyingBlocks F)) a) (hr : 0 ≤ r) (h : r < a) :
    ∃ i, EventuallyFloor (F i) r := by
  by_contra hn
  apply h.not_ge
  apply ha.2
  rintro _ ⟨n,m,hp,⟨i,hm⟩,rfl⟩
  exact le_of_not_gt fun lt => hn ⟨i,eventual_of_better_block (hs i) hp hm hr lt⟩

variable {h a b : ℕ} (X : ZeroInterDuality.Experiment h a)
    (Y : ZeroInterDuality.Experiment h b)

/-- The policy may impose arbitrary restrictions, provided they are
independent of the input and output block lengths. -/
def keptFamily (P : ∀ c : ℕ, ZeroInterDuality.Experiment h c → Prop)
    (z : Σ c : ℕ, {K : ZeroInterDuality.Experiment h c // P c K}) :=
  fixedBlocks X Y z.2.val

theorem kept_family_upper (P : ∀ c : ℕ, ZeroInterDuality.Experiment h c → Prop)
    (hx : ZeroInterDuality.IsValidExperiment X) (hy : ZeroInterDuality.IsValidExperiment Y) :
    upperBounds (blockSlopes (varyingBlocks (keptFamily X Y P))) =
    upperBounds (oneChoiceRates (keptFamily X Y P)) :=
  choice_upper_eq _ (fun z => fixed_stable X Y z.2.val
    (fun i => ((zero_valid_iff X).mp hx i).2) (fun i => ((zero_valid_iff Y).mp hy i).2))

theorem pairwise_upper (hx : ZeroInterDuality.IsValidExperiment X)
    (hy : ZeroInterDuality.IsValidExperiment Y) :
    upperBounds (blockSlopes (fun n m => ZeroInterDuality.CatalyticConvertible
      (ZeroInterDuality.expTensorPow X n) (ZeroInterDuality.expTensorPow Y m))) =
    upperBounds (oneChoiceRates (keptFamily X Y (fun _ => PairwiseAux))) := by
  rw [← kept_family_upper X Y _ hx hy]
  congr 2
  funext n m
  apply propext
  rw [zero_catalytic_iff]
  constructor
  · rintro ⟨c,K,hK,hc⟩
    exact ⟨⟨c,K,hK⟩,hc⟩
  · rintro ⟨⟨c,K,hK⟩,hc⟩
    exact ⟨c,K,hK,hc⟩

theorem faithful_upper (hx : ZeroInterDuality.IsValidExperiment X)
    (hy : ZeroInterDuality.IsValidExperiment Y) :
    upperBounds (blockSlopes (fun n m => ZeroInterDuality.FaithfulCatalyticConvertible
      (ZeroInterDuality.expTensorPow X n) (ZeroInterDuality.expTensorPow Y m))) =
    upperBounds (oneChoiceRates (keptFamily X Y (fun _ => FaithfulAux))) := by
  rw [← kept_family_upper X Y _ hx hy]
  congr 2
  funext n m
  apply propext
  rw [zero_faithful_catalytic_iff]
  constructor
  · rintro ⟨c,K,hK,hc⟩
    exact ⟨⟨c,K,hK⟩,hc⟩
  · rintro ⟨⟨c,K,hK⟩,hc⟩
    exact ⟨c,K,hK,hc⟩

end QuantumCommon
