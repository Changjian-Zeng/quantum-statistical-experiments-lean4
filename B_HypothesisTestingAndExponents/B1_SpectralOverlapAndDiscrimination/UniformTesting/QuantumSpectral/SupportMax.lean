import QuantumSpectral.UniformSupport

/-! Attainment of an optimal scalar at fixed support size. -/
namespace QuantumSpectral
open Matrix Set ZeroInterDuality
open scoped MatrixOrder ComplexOrder

private theorem prior_space_compact (k : ℕ) : CompactSpace {w : Fin k → ℝ // Prior w} := by
  suffices hc : IsCompact {w : Fin k → ℝ | Prior w} from isCompact_iff_compactSpace.mp hc
  have e : {w : Fin k → ℝ | Prior w} = Icc 0 1 ∩ {w | (∑ i, w i) = 1} := by
    ext w
    constructor
    · rintro ⟨hw,one⟩
      exact ⟨⟨hw,fun i => (Finset.single_le_sum (f := w) (fun j _ => hw j)
        (Finset.mem_univ i)).trans_eq one⟩,one⟩
    · exact fun h => ⟨h.1.1,h.2⟩
  rw [e]
  exact isCompact_Icc.inter_right (isClosed_eq (by fun_prop) continuous_const)

variable {K : Type} [TopologicalSpace K] [CompactSpace K] {m : ℕ}

theorem supports_joint_closed {X : Type} [TopologicalSpace X] (k : ℕ)
    (A : X → K → Space m) (C : X → Space m)
    (ka : Continuous (fun s : X × K => A s.1 s.2)) (kc : Continuous C) :
    IsClosed {x | Supports k (A x) (C x)} := by
  let Y := (Fin k → K) × {w : Fin k → ℝ // Prior w}
  have : CompactSpace {w : Fin k → ℝ // Prior w} := prior_space_compact k
  have : CompactSpace Y := by unfold Y; infer_instance
  let W (n : ℕ) := {s : X × Y | MixedDom (A s.1 ∘ s.2.1) (C s.1) n s.2.2.val}
  have closed (n : ℕ) : IsClosed (W n) := by
    have lhs : Continuous (fun s : X × Y => matTensorPow (C s.1) n) :=
      (word_continuous n).comp (kc.comp continuous_fst)
    have rhs : Continuous (fun s : X × Y =>
        ∑ i, s.2.2.val i • matTensorPow (A s.1 (s.2.1 i)) n) := by
      apply continuous_finsetSum
      intro i _
      have a : Continuous (fun s : X × Y => s.2.2.val i) :=
        (continuous_apply i).comp (continuous_subtype_val.comp
          (continuous_snd.comp continuous_snd))
      have z : Continuous (fun s : X × Y => (s.1,s.2.1 i)) :=
        continuous_fst.prodMk ((continuous_apply i).comp (continuous_fst.comp continuous_snd))
      exact a.smul ((word_continuous n).comp (ka.comp z))
    exact isClosed_le lhs rhs
  have eq : {x | Supports k (A x) (C x)} = Prod.fst '' (⋂ n, W n) := by
    ext x
    constructor
    · rintro ⟨p,w,hw,h⟩
      exact ⟨(x,p,⟨w,hw⟩),mem_iInter.mpr h,rfl⟩
    · rintro ⟨⟨y,p,w⟩,h,rfl⟩
      exact ⟨p,w.val,w.property,mem_iInter.mp h⟩
  rw [eq]
  exact isClosedMap_fst_of_compactSpace _ (isClosed_iInter closed)

theorem support_max {A : K → Space m} (ka : Continuous A) (C : Space m) (k : ℕ) (u : ℝ)
    (h : {t : ℝ | 0 ≤ t ∧ Supports k A (t • C)}.Nonempty)
    (b : ∀ t : ℝ, 0 ≤ t → Supports k A (t • C) → t ≤ u) :
    ∃ t, IsGreatest {t : ℝ | 0 ≤ t ∧ Supports k A (t • C)} t := by
  have closed : IsClosed {t : ℝ | Supports k A (t • C)} :=
    supports_joint_closed k (fun _ : ℝ => A) (fun t => t • C)
      (ka.comp continuous_snd) (continuous_id.smul continuous_const)
  have eq : {t : ℝ | 0 ≤ t ∧ Supports k A (t • C)} =
      Icc 0 u ∩ {t : ℝ | Supports k A (t • C)} :=
    Set.ext fun t => ⟨fun ht => ⟨⟨ht.1,b t ht.1 ht.2⟩,ht.2⟩,fun ht => ⟨ht.1.1,ht.2⟩⟩
  rw [eq] at h ⊢
  exact (isCompact_Icc.inter_right closed).exists_isGreatest h

end QuantumSpectral
