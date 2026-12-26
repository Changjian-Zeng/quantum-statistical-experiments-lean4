import QuantumSpectral.StrongBase
import QuantumSpectral.StrongFrame
import ZeroInterDuality.SymmetricCompression

noncomputable section
namespace QuantumSpectral
open Set ZeroInterDuality

variable {m : ℕ}

def wordSpan (T : Set (Space m)) (n : ℕ) :=
  Submodule.span ℂ (range (fun x : ↥T => matTensorPow x.val n))

/-- All matrix entries of a tensor power depend only on the joint type of
the row and column. The bound also applies to an empty family. -/
theorem wordSpan_bound (T : Set (Space m)) (n : ℕ) :
    Module.finrank ℂ (wordSpan T n) ≤ (n+1)^(m^2) := by
  classical
  let H := (Fin m × Fin m) → Fin (n+1)
  let τ (i j : Fin (m^n)) := jointType (tupleEquivPow m n i) (tupleEquivPow m n j)
  let L : (H → ℂ) →ₗ[ℂ] Space (m^n) :=
    { toFun := fun u => Matrix.of fun i j => u (τ i j)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have le : wordSpan T n ≤ LinearMap.range L := by
    apply Submodule.span_le.mpr
    rintro _ ⟨x,rfl⟩
    let A := matTensorPow x.val n
    let u (h : H) := if e : ∃ i j, τ i j = h then A e.choose e.choose_spec.choose else 0
    refine ⟨u,?_⟩
    ext i j
    have e : ∃ i' j', τ i' j' = τ i j := ⟨i,j,rfl⟩
    change u (τ i j) = A i j
    rw [show u (τ i j) = A e.choose e.choose_spec.choose from dite_eq_left e]
    have eq := symSubalg_eq_of_jointType_eq (matTensorPow_mem_symSubalg x.val n)
      e.choose_spec.choose_spec
    simpa only [Equiv.symm_apply_apply] using eq
  refine (Submodule.finrank_mono le).trans (L.finrank_range_le.trans_eq ?_)
  rw [Module.finrank_pi (R := ℂ)]
  dsimp [H]
  rw [Fintype.card_fun, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, pow_two]

theorem wordSpan_pos {T : Set (Space m)} (ht : StateFamily T) (n : ℕ) :
    0 < Module.finrank ℂ (wordSpan T n) := by
  obtain ⟨Y,hY⟩ := ht.1
  let X : wordSpan T n := ⟨matTensorPow Y n, Submodule.subset_span ⟨⟨Y,hY⟩,rfl⟩⟩
  apply Module.finrank_pos_iff.mpr
  refine ⟨X,0,fun e => ?_⟩
  have h : matTensorPow Y n = 0 := congrArg Subtype.val e
  have tr := congrArg Matrix.trace h
  rw [matTensorPow_trace,(ht.2 Y hY).2,one_pow,Matrix.trace_zero] at tr
  exact one_ne_zero tr

open scoped Matrix.Norms.Frobenius in
/-- A compact family admits a spanning list of tensor powers with uniformly
bounded coefficients. The labels all belong to the original family. -/
theorem wordSpan_frame {T : Set (Space m)} (hc : IsCompact T) (n : ℕ) :
    ∃ p : Fin (Module.finrank ℂ (wordSpan T n)) → ↥T, ∀ Y ∈ T,
      ∃ c : Fin (Module.finrank ℂ (wordSpan T n)) → ℂ, (∀ i, ‖c i‖ ≤ 1) ∧
        matTensorPow Y n = ∑ i, c i • matTensorPow (p i).val n := by
  let _ : CompactSpace ↥T := isCompact_iff_compactSpace.mp hc
  let W := wordSpan T n
  let z (X : ↥T) : W := ⟨matTensorPow X.val n, Submodule.subset_span ⟨X,rfl⟩⟩
  have hz : Continuous z := ((word_continuous n).comp continuous_subtype_val).subtype_mk _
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
  obtain ⟨p,hp⟩ := compact_frame z hz full
  refine ⟨p,fun Y hY => ?_⟩
  obtain ⟨c,hc',eq⟩ := hp ⟨Y,hY⟩
  refine ⟨c,hc',?_⟩
  have he := congrArg W.subtype eq
  rw [map_sum] at he
  simp only [map_smul] at he
  exact he

end QuantumSpectral
