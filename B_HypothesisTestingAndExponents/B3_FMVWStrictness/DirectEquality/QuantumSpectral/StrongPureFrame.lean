import QuantumSpectral.StrongApproxFrame
import QuantumSpectral.StrongClosure
import QuantumSpectral.StrongPure

namespace QuantumSpectral
open Matrix Set ZeroInterDuality

def PureFamily (T : Set (Space 2)) : Prop :=
  ∀ Y ∈ T, ∃ v : Fin 2 → ℂ, Y = vecMulVec v (star v)

variable {T : Set (Space 2)}

theorem pureSpan_pos (ht : StateFamily T) (hp : PureFamily T) (n : ℕ) :
    0 < Module.finrank ℂ (pureSpan T n) := by
  obtain ⟨Y,hY⟩ := ht.1
  obtain ⟨v,rfl⟩ := hp Y hY
  let x : pureSpan T n := ⟨PureWord v n, Submodule.subset_span ⟨⟨v,hY⟩,rfl⟩⟩
  apply Module.finrank_pos_iff.mpr
  refine ⟨x,0,fun e => ?_⟩
  have h : PureWord v n = 0 := congrArg Subtype.val e
  have tr := congrArg Matrix.trace (pure_tensor v n)
  rw [matTensorPow_trace, (ht.2 _ hY).2, one_pow, h] at tr
  simp at tr

theorem pureSet_compact (ht : StateFamily T) (hc : IsCompact T) : IsCompact (PureSet T) := by
  have hf : Continuous (fun v : Fin 2 → ℂ => vecMulVec v (star v)) := by
    apply continuous_matrix
    intro i j
    exact (continuous_apply i).mul (continuous_apply j).star
  have closed : IsClosed (PureSet T) := hc.isClosed.preimage hf
  have hk : IsCompact (Set.pi univ (fun _ : Fin 2 => Metric.closedBall (0:ℂ) 1)) :=
    isCompact_univ_pi fun _ => isCompact_closedBall _ _
  apply hk.of_isClosed_subset closed
  intro v hv i _
  have tr := congrArg Complex.re (ht.2 (vecMulVec v (star v)) hv).2
  simp only [Matrix.trace, diag_apply, vecMulVec_apply, Pi.star_apply, RCLike.star_def,
    Complex.mul_conj', ← Complex.ofReal_pow, Complex.re_sum, Complex.ofReal_re, Complex.one_re] at tr
  have hi : ‖v i‖ ^ 2 ≤ 1 := (Finset.single_le_sum (fun j _ => sq_nonneg ‖v j‖)
    (Finset.mem_univ i)).trans_eq tr
  rw [Metric.mem_closedBall, dist_zero_right]
  nlinarith

private theorem pure_frame_bound (ht : StateFamily T) (n : ℕ) {C : ℝ}
    (hC : (C = 1 ∧ IsCompact T) ∨ 1 < C) :
    ∃ p : Fin (Module.finrank ℂ (pureSpan T n)) → ↥(PureSet T), ∀ v ∈ PureSet T,
      ∃ c : Fin (Module.finrank ℂ (pureSpan T n)) → ℂ, (∀ i, ‖c i‖ ≤ C) ∧
        PureWord v n = ∑ i, c i • PureWord (p i).val n := by
  let W := pureSpan T n
  let z (v : ↥(PureSet T)) : W := ⟨PureWord v.val n, Submodule.subset_span ⟨v, rfl⟩⟩
  have full : Submodule.span ℂ (range z) = ⊤ := by
    have image : (Submodule.span ℂ (range z)).map W.subtype = W := by
      rw [Submodule.map_span, ← Set.range_comp]
      rfl
    rw [eq_top_iff]
    intro X _
    have hx : X.val ∈ (Submodule.span ℂ (range z)).map W.subtype := by
      rw [image]
      exact X.property
    obtain ⟨Y,hY,e⟩ := hx
    exact (show Y = X from Subtype.ext e) ▸ hY
  have base : ∃ p : Fin (Module.finrank ℂ W) → ↥(PureSet T), ∀ v : ↥(PureSet T),
      ∃ c : Fin (Module.finrank ℂ W) → ℂ, (∀ i, ‖c i‖ ≤ C) ∧ z v = ∑ i, c i • z (p i) := by
    rcases hC with ⟨rfl,hc⟩ | hC
    · let _ := isCompact_iff_compactSpace.mp (pureSet_compact ht hc)
      exact compact_frame z (((pure_continuous n).comp continuous_subtype_val).subtype_mk _) full
    · have hk := (pureSet_compact ht.closed_family ht.compact_closure).image (pure_continuous n)
      have hclosed : IsClosed (W : Set (Fin (2^n) → ℂ)) := W.isClosed_of_finiteDimensional
      refine approximate_frame z (hclosed.isClosedEmbedding_subtypeVal.isCompact_preimage hk) ?_ full hC
      rintro _ ⟨v, rfl⟩
      exact ⟨v.val, subset_closure v.property, rfl⟩
  obtain ⟨p,hp⟩ := base
  refine ⟨p,fun v hv => ?_⟩
  obtain ⟨c,hc,eq⟩ := hp ⟨v,hv⟩
  refine ⟨c,hc,?_⟩
  have he := congrArg W.subtype eq
  simp only [map_sum, map_smul] at he
  exact he

theorem pure_frame (ht : StateFamily T) (_hp : PureFamily T) (n : ℕ) :
    ∃ p : Fin (Module.finrank ℂ (pureSpan T n)) → ↥(PureSet T), ∀ v ∈ PureSet T,
      ∃ c : Fin (Module.finrank ℂ (pureSpan T n)) → ℂ, (∀ i, ‖c i‖ ≤ 2) ∧
        PureWord v n = ∑ i, c i • PureWord (p i).val n :=
  pure_frame_bound ht n (Or.inr one_lt_two)

theorem pure_frame_compact (ht : StateFamily T) (_hp : PureFamily T) (hc : IsCompact T) (n : ℕ) :
    ∃ p : Fin (Module.finrank ℂ (pureSpan T n)) → ↥(PureSet T), ∀ v ∈ PureSet T,
      ∃ c : Fin (Module.finrank ℂ (pureSpan T n)) → ℂ, (∀ i, ‖c i‖ ≤ 1) ∧
        PureWord v n = ∑ i, c i • PureWord (p i).val n :=
  pure_frame_bound ht n (Or.inl ⟨rfl,hc⟩)

end QuantumSpectral
