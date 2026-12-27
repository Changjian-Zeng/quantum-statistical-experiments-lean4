import AcoTBoolean

namespace ArithmeticCriticalObstruction
open Set Filter Topology

variable {X Z : Type} [TopologicalSpace X] [TopologicalSpace Z] {ι : Type}

theorem finite_atom {s : Set X} (hs : IsOpen s ∨ IsClosed s) : s ∈ finiteTests X :=
  BooleanSubalgebra.subset_closure hs

theorem weak_readings (f g : ι → X → ℝ) (hf : ∀ i, Continuous (f i))
    (hg : ∀ i, Continuous (g i)) : IsClosed {x | ∀ i, f i x ≤ g i x} := by
  rw [Set.ofPred_forall]
  exact isClosed_iInter fun i => isClosed_le (hf i) (hg i)

theorem strict_readings (f g : ι → X → ℝ) (hf : ∀ i, Continuous (f i))
    (hg : ∀ i, Continuous (g i)) : IsOpen {x | ∃ i, f i x < g i x} := by
  rw [Set.ofPred_exists]
  exact isOpen_iUnion fun i => isOpen_lt (hf i) (hg i)

theorem continuous_maximum {K : Set Z} (hk : IsCompact K) (f : X → Z → ℝ)
    (h : Continuous (Function.uncurry f)) :
    Continuous (fun x => sSup (f x '' K)) :=
  hk.continuous_sSup h

theorem continuous_minimum {K : Set Z} (hk : IsCompact K) (f : X → Z → ℝ)
    (h : Continuous (Function.uncurry f)) :
    Continuous (fun x => sInf (f x '' K)) :=
  hk.continuous_sInf h

theorem closed_every {s : Set (X × Z)} (hs : IsClosed s) :
    IsClosed {x | ∀ z : Z, (x,z) ∈ s} := by
  rw [Set.ofPred_forall]
  exact isClosed_iInter fun z => hs.preimage (continuous_id.prodMk continuous_const)

theorem open_some {s : Set (X × Z)} (hs : IsOpen s) :
    IsOpen {x | ∃ z : Z, (x,z) ∈ s} := by
  rw [Set.ofPred_exists]
  exact isOpen_iUnion fun z => hs.preimage (continuous_id.prodMk continuous_const)

variable [CompactSpace Z]

theorem compact_closed_some {s : Set (X × Z)} (hs : IsClosed s) :
    IsClosed {x | ∃ z : Z, (x,z) ∈ s} := by
  have he : {x | ∃ z : Z, (x,z) ∈ s} = Prod.fst '' s := by
    ext x
    constructor
    · rintro ⟨z,hz⟩
      exact ⟨(x,z),hz,rfl⟩
    rintro ⟨⟨y,z⟩,hz,rfl⟩
    exact ⟨z,hz⟩
  rw [he]
  exact isClosedMap_fst_of_compactSpace _ hs

theorem compact_open_every {s : Set (X × Z)} (hs : IsOpen s) :
    IsOpen {x | ∀ z : Z, (x,z) ∈ s} := by
  have he : {x | ∀ z : Z, (x,z) ∈ s} = {x | ∃ z : Z, (x,z) ∈ sᶜ}ᶜ := by
    ext x
    simp
  rw [he]
  exact (compact_closed_some hs.isClosed_compl).isOpen_compl

end ArithmeticCriticalObstruction

