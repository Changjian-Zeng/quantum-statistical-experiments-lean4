import QuantumCommon.TapWord
import QuantumCommon.OrbitProduct

/-! Rank bounds from an invariant range containing a product vector.
The second factor may depend on the word, provided it never vanishes. -/
namespace QuantumCommon
open Matrix CatalystCenterPetz
open scoped Kronecker ComplexOrder
variable {σ : Type} {d a : ℕ} {X : σ → Matrix (Fin d) (Fin d) ℂ}
    {D : σ → Matrix (Fin a) (Fin a) ℂ} {E : Matrix (Fin d) (Fin d) ℂ}
    {K : Matrix (Fin d × Fin a) (Fin d × Fin a) ℂ}
    {u : Fin d → ℂ} {v w : Fin a → ℂ}

theorem tap_independent {ι : Type} [Fintype ι]
    {f : ι → Fin d → ℂ} {g : ι → Fin a → ℂ}
    (hf : LinearIndependent ℂ f) (hg : ∀ i, g i ≠ 0) :
    LinearIndependent ℂ (fun i (z : Fin d × Fin a) => f i z.1 * g i z.2) := by
  rw [Fintype.linearIndependent_iff] at hf ⊢
  intro c hc i
  obtain ⟨b,hb⟩ := Function.ne_iff.mp (hg i)
  have h : ∑ j, (c j * g j b) • f j = 0 := by
    funext x
    have h' := congrFun hc (x,b)
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply] at h' ⊢
    rw [← h']
    exact Finset.sum_congr rfl fun j _ => by ring
  exact (mul_eq_zero.mp (hf _ h i)).resolve_right hb

private theorem tap_mem
    (hk : ∀ i, K * (X i ⊗ₖ D i) = (X i ⊗ₖ D i) * K)
    (hf : (fun z => u z.1 * w z.2) ∈ LinearMap.range K.mulVecLin)
    (l : List σ) :
    (fun z => tapWord X l u z.1 * tapWord D l w z.2) ∈ LinearMap.range K.mulVecLin := by
  induction l with
  | nil => exact hf
  | cons i l ih =>
    obtain ⟨x,hs⟩ := ih
    refine ⟨(X i ⊗ₖ D i) *ᵥ x,?_⟩
    rw [mulVecLin_apply] at hs
    rw [mulVecLin_apply,mulVec_mulVec,hk,← mulVec_mulVec,hs,orbit_product_vector]
    rfl

theorem tap_rank_range (hx : ∀ i, (X i).IsHermitian) (hd : ∀ i, (D i).PosDef)
    (he : IsMinProjIn (rowComm X) E) (hu : u ≠ 0) (heu : E *ᵥ u = u) (hw : w ≠ 0)
    (hk : ∀ i, K * (X i ⊗ₖ D i) = (X i ⊗ₖ D i) * K)
    (hf : (fun z => u z.1 * w z.2) ∈ LinearMap.range K.mulVecLin) :
    E.rank ≤ K.rank := by
  classical
  let f := fun l : List σ => tapWord X l u
  obtain ⟨ι,b,_,hspan,hind⟩ := exists_linearIndependent' ℂ f
  let _ : Finite ι := hind.finite
  let _ : Fintype ι := Fintype.ofFinite ι
  have hne (l : List σ) : tapWord D l w ≠ 0 := by
    induction l with
    | nil => exact hw
    | cons i l ih =>
      intro hz
      apply ih
      apply Matrix.mulVec_injective_of_isUnit (hd i).isUnit
      rw [mulVec_zero]
      exact hz
  let g : ι → LinearMap.range K.mulVecLin := fun i => ⟨_,tap_mem hk hf (b i)⟩
  have hg : LinearIndependent ℂ g :=
    LinearIndependent.of_comp (LinearMap.range K.mulVecLin).subtype
      (tap_independent hind (fun i => hne (b i)))
  have heq : E.rank = Fintype.card ι := by
    change Module.finrank ℂ (LinearMap.range E.mulVecLin) = _
    rw [tap_range_eq hx he hu heu,← hspan]
    exact finrank_span_eq_card hind
  exact heq.le.trans hg.fintype_card_le_finrank

theorem tap_rank (hx : ∀ i, (X i).IsHermitian) (hd : ∀ i, (D i).PosDef)
    (he : IsMinProjIn (rowComm X) E) (hu : u ≠ 0) (heu : E *ᵥ u = u) (hw : w ≠ 0)
    (hk : ∀ i, K * (X i ⊗ₖ D i) = (X i ⊗ₖ D i) * K)
    (hf : K *ᵥ (fun z => u z.1 * v z.2) = (fun z => u z.1 * w z.2)) :
    E.rank ≤ K.rank :=
  tap_rank_range hx hd he hu heu hw hk ⟨_,hf⟩

end QuantumCommon
