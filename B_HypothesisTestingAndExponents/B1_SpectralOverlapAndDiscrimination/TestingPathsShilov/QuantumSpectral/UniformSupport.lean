import QuantumSpectral.FiniteInterior

/-! Compactness of a bounded number of labels and their common prior. -/
noncomputable section
namespace QuantumSpectral
open Matrix Set Filter ZeroInterDuality
open scoped MatrixOrder ComplexOrder Topology

variable {m : ℕ} {K : Type}

def Supports (k : ℕ) (A : K → Space m) (C : Space m) : Prop :=
  ∃ p : Fin k → K, FixedDom (A ∘ p) C

def Through (k : ℕ) (A : K → Space m) (C : Space m) (N : ℕ) : Prop :=
  ∃ p : Fin k → K, ∃ w : Fin k → ℝ, Prior w ∧ ∀ n ≤ N, MixedDom (A ∘ p) C n w

private theorem compact_priors (k : ℕ) : IsCompact {w : Fin k → ℝ | Prior w} := by
  have e : {w : Fin k → ℝ | Prior w} =
      Icc 0 1 ∩ {w | (∑ i, w i) = 1} := by
    ext w
    constructor
    · rintro ⟨hw,one⟩
      exact ⟨⟨hw,fun i => (Finset.single_le_sum (f := w) (fun j _ => hw j)
        (Finset.mem_univ i)).trans_eq one⟩,one⟩
    · exact fun h => ⟨h.1.1,h.2⟩
  rw [e]
  exact isCompact_Icc.inter_right (isClosed_eq (by fun_prop) continuous_const)

private abbrev Choices (k : ℕ) (K : Type) :=
  (Fin k → K) × {w : Fin k → ℝ // Prior w}

variable [TopologicalSpace K] [CompactSpace K] {A : K → Space m}

omit [CompactSpace K] in
private theorem closed_choices {X : Type} [TopologicalSpace X] (k : ℕ)
    (B : X → K → Space m) (C : Space m) (S : Set ℕ)
    (kb : Continuous (fun p : X × K => B p.1 p.2)) :
    IsClosed {p : X × Choices k K | ∀ n ∈ S,
      MixedDom (B p.1 ∘ p.2.1) C n p.2.2.val} := by
  apply isClosed_of_closure_subset
  intro p hp n hn
  have cont : Continuous (fun q : X × Choices k K =>
      ∑ i, q.2.2.val i • matTensorPow (B q.1 (q.2.1 i)) n) := by
    apply continuous_finsetSum
    intro i _
    have w : Continuous (fun q : X × Choices k K => q.2.2.val i) :=
      (continuous_apply i).comp (continuous_subtype_val.comp
        (continuous_snd.comp continuous_snd))
    have z : Continuous (fun q : X × Choices k K => (q.1,q.2.1 i)) :=
      continuous_fst.prodMk ((continuous_apply i).comp (continuous_fst.comp continuous_snd))
    exact w.smul ((word_continuous n).comp (kb.comp z))
  have closed : IsClosed {q : X × Choices k K | MixedDom (B q.1 ∘ q.2.1) C n q.2.2.val} :=
    isClosed_le continuous_const cont
  refine closure_minimal ?_ closed hp
  exact fun _ h => h n hn

theorem support_cutoffs (k : ℕ) (ka : Continuous A) (C : Space m) :
    Supports k A C ↔ ∀ N, Through k A C N := by
  constructor
  · rintro ⟨p,w,hw,h⟩ N
    exact ⟨p,w,hw,fun n _ => h n⟩
  intro cut
  have : CompactSpace {w : Fin k → ℝ // Prior w} :=
    isCompact_iff_compactSpace.mp (compact_priors k)
  let D (N : ℕ) := {p : Choices k K | ∀ n ≤ N, MixedDom (A ∘ p.1) C n p.2.val}
  have closed (N : ℕ) : IsClosed (D N) :=
    (closed_choices k (fun _ : Unit => A) C (Iic N) (ka.comp continuous_snd)).preimage
      (show Continuous (fun p : Choices k K => ((),p)) by fun_prop)
  have ne (N : ℕ) : (D N).Nonempty := by
    obtain ⟨p,w,hw,h⟩ := cut N
    exact ⟨(p,⟨w,hw⟩),h⟩
  have ant (N : ℕ) : D (N+1) ⊆ D N :=
    fun _ h n hn => h n (hn.trans (Nat.le_succ _))
  obtain ⟨p,hp⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    D ant ne (closed 0).isCompact closed
  exact ⟨p.1,p.2.val,p.2.property,fun n => mem_iInter.mp hp n n le_rfl⟩

theorem supports_closed {X : Type} [TopologicalSpace X] (k : ℕ)
    (B : X → K → Space m) (C : Space m)
    (kb : Continuous (fun p : X × K => B p.1 p.2)) :
    IsClosed {x | Supports k (B x) C} := by
  have : CompactSpace {w : Fin k → ℝ // Prior w} :=
    isCompact_iff_compactSpace.mp (compact_priors k)
  let W := {p : X × Choices k K | ∀ n ∈ (univ : Set ℕ),
    MixedDom (B p.1 ∘ p.2.1) C n p.2.2.val}
  have e : {x | Supports k (B x) C} = Prod.fst '' W := by
    ext x
    constructor
    · rintro ⟨p,w,hw,h⟩
      exact ⟨(x,p,⟨w,hw⟩),fun n _ => h n,rfl⟩
    · rintro ⟨⟨y,p,w⟩,h,rfl⟩
      exact ⟨p,w.val,w.property,fun n => h n (mem_univ _)⟩
  rw [e]
  exact isClosedMap_fst_of_compactSpace W (closed_choices k B C univ kb)

theorem through_closed {X : Type} [TopologicalSpace X] (k N : ℕ)
    (B : X → K → Space m) (C : Space m)
    (kb : Continuous (fun p : X × K => B p.1 p.2)) :
    IsClosed {x | Through k (B x) C N} := by
  have : CompactSpace {w : Fin k → ℝ // Prior w} :=
    isCompact_iff_compactSpace.mp (compact_priors k)
  let W := {p : X × Choices k K | ∀ n ∈ Iic N,
    MixedDom (B p.1 ∘ p.2.1) C n p.2.2.val}
  have e : {x | Through k (B x) C N} = Prod.fst '' W := by
    ext x
    constructor
    · rintro ⟨p,w,hw,h⟩
      exact ⟨(x,p,⟨w,hw⟩),h,rfl⟩
    · rintro ⟨⟨y,p,w⟩,h,rfl⟩
      exact ⟨p,w.val,w.property,h⟩
  rw [e]
  exact isClosedMap_fst_of_compactSpace W (closed_choices k B C (Iic N) kb)

theorem support_limit (k : ℕ) (ka : Continuous A) (ha : ∀ x, (A x).PosSemidef)
    (C : Space m) :
    Supports k A C ↔ ∃ᶠ ε : ℝ in 𝓝[>] 0, Supports k (fun x => A x + ε • (1 : Space m)) C := by
  let B : ℝ → K → Space m := fun ε x => A x + ε • (1 : Space m)
  have kb : Continuous (fun p : ℝ × K => B p.1 p.2) :=
    (ka.comp continuous_snd).add (continuous_fst.smul continuous_const)
  constructor
  · rintro ⟨p,w,hw,h⟩
    have pos : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε := self_mem_nhdsWithin
    refine (pos.mono fun ε hε => ?_).frequently
    refine ⟨p,w,hw,fun n => (h n).trans (Finset.sum_le_sum fun i _ => ?_)⟩
    have up : A (p i) ≤ B ε (p i) :=
      le_add_of_nonneg_right (PosSemidef.one.smul hε.le).nonneg
    rw [Matrix.le_iff,← smul_sub]
    exact (Matrix.le_iff.mp (tensor_monotone (ha _) up n)).smul (hw.1 i)
  · intro h
    have zero : Supports k (B 0) C := (supports_closed k B C kb).mem_of_frequently_of_tendsto
      (f := id) h nhdsWithin_le_nhds
    simpa [B] using zero

theorem joint_limit (k : ℕ) (ka : Continuous A) (ha : ∀ x, (A x).PosSemidef)
    (C : Space m) :
    Supports k A C ↔ ∀ N : ℕ, ∃ᶠ ε : ℝ in 𝓝[>] 0,
      Through k (fun x => A x + ε • (1 : Space m)) C N := by
  constructor
  · intro h N
    refine ((support_limit k ka ha C).mp h).mono ?_
    rintro ε ⟨p,w,hw,all⟩
    exact ⟨p,w,hw,fun n _ => all n⟩
  · intro h
    apply (support_cutoffs k ka C).mpr
    intro N
    let B : ℝ → K → Space m := fun ε x => A x + ε • (1 : Space m)
    have kb : Continuous (fun p : ℝ × K => B p.1 p.2) :=
      (ka.comp continuous_snd).add (continuous_fst.smul continuous_const)
    have zero : Through k (B 0) C N :=
      (through_closed k N B C kb).mem_of_frequently_of_tendsto (f := id) (h N) nhdsWithin_le_nhds
    simpa [B] using zero

end QuantumSpectral
