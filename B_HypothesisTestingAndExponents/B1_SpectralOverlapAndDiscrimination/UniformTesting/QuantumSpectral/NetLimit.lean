import QuantumSpectral.FiniteInterior

/-! Atomic domination on arbitrarily small positive perturbations suffices. -/
noncomputable section
namespace QuantumSpectral
open Matrix Set Filter
open scoped MatrixOrder ComplexOrder Topology

variable {K : Type} {m : ℕ} {A : K → Space m} {C : Space m}

theorem atomic_to_max (ha : ∀ i, (A i).PosSemidef) (hc : C.PosSemidef)
    (h : AtomicDom A C) : TrialMax A C := by
  obtain ⟨k,p,fix⟩ := h
  have : Nonempty (Fin k) := by
    by_contra! empty
    obtain ⟨w,hw,_⟩ := fix
    have one := hw.2
    simp at one
  have mx := (tensor_dominance (A := A ∘ p) (fun i => ha (p i)) hc).1.mpr fix
  intro n f hf
  obtain ⟨i,hi⟩ := mx n f hf
  exact ⟨p i,hi⟩

variable [TopologicalSpace K] [CompactSpace K]

/-- Compactness of the labels closes each test constraint separately.
The finite witnesses need neither a common cardinality nor common labels. -/
theorem trial_max_closed {X : Type} [TopologicalSpace X]
    (B : X → K → Space m) (C : Space m)
    (kb : Continuous (fun p : X × K => B p.1 p.2))
    (hb : ∀ t i, (B t i).PosSemidef) : IsClosed {t | TrialMax (B t) C} := by
  apply isClosed_of_closure_subset
  intro t ht n f hf
  let W := {p : X × K | f C ≤ f (B p.1 p.2)}
  have closed : IsClosed (Prod.fst '' W) :=
    isClosedMap_fst_of_compactSpace W
      (isClosed_le continuous_const (hf.continuous kb fun p => hb _ _))
  have sub : {u | TrialMax (B u) C} ⊆ Prod.fst '' W := by
    intro u hu
    obtain ⟨i,hi⟩ := hu n f hf
    exact ⟨(u,i),hi,rfl⟩
  obtain ⟨⟨u,i⟩,hi,e⟩ := closure_minimal sub closed ht
  change u = t at e
  subst u
  exact ⟨i,hi⟩

theorem net_limit_often (ka : Continuous A) (ha : ∀ i, (A i).PosSemidef)
    (hc : C.PosSemidef)
    (h : ∃ᶠ ε : ℝ in 𝓝[>] 0, AtomicDom (fun x => A x + ε • (1 : Space m)) C) :
    TrialMax A C := by
  let B : ℝ → K → Space m := fun ε x => A x + max ε 0 • (1 : Space m)
  have kb : Continuous (fun p : ℝ × K => B p.1 p.2) :=
    (ka.comp continuous_snd).add ((continuous_fst.max continuous_const).smul continuous_const)
  have hb (ε : ℝ) (i : K) : (B ε i).PosSemidef :=
    (ha _).add (PosSemidef.one.smul (le_max_right ε 0))
  have pos : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε := self_mem_nhdsWithin
  have good : ∃ᶠ ε : ℝ in 𝓝[>] 0, TrialMax (B ε) C := by
    refine (h.and_eventually pos).mono fun ε hh => atomic_to_max (hb ε) hc ?_
    simpa only [B,max_eq_left hh.2.le] using hh.1
  have z : TrialMax (B 0) C :=
    (trial_max_closed B C kb hb).mem_of_frequently_of_tendsto
      (f := id) good nhdsWithin_le_nhds
  simpa [B] using z

theorem net_limit (ka : Continuous A) (ha : ∀ i, (A i).PosSemidef)
    (hc : C.PosSemidef)
    (h : ∀ ε : ℝ, 0 < ε → AtomicDom (fun x => A x + ε • (1 : Space m)) C) :
    TrialMax A C := by
  have pos : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε := self_mem_nhdsWithin
  exact net_limit_often ka ha hc (pos.mono h).frequently

end QuantumSpectral
