import QuantumCommon.SynthesisCore

namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped Kronecker
variable {ι ο τ : Type} [Fintype ι] [Fintype ο]

/-- Labels detected by a linear functional. -/
def ProbeRows (X : τ → Matrix ι ι ℂ) (f : ι → ℂ) : Set τ :=
  {i | ∃ v ∈ LinearMap.range (X i).mulVecLin, f ⬝ᵥ v ≠ 0}

/-- A rank-one branch respects the supports if its output lies in the
intersection of the detected target supports. -/
theorem fits_probe {X : τ → Matrix ι ι ℂ} {Y : τ → Matrix ο ο ℂ}
    {f : ι → ℂ} {u : ο → ℂ} (hu : InCommon Y (ProbeRows X f) u) :
    FitsRows X Y (vecMulVec u f) := by
  intro i v hv
  have he : vecMulVec u f *ᵥ v = (f ⬝ᵥ v) • u := by
    ext k
    simp [mulVec, dotProduct, vecMulVec_apply, Finset.mul_sum, mul_comm, mul_left_comm]
  rw [he]
  by_cases h : f ⬝ᵥ v = 0
  · rw [h,zero_smul]
    exact Submodule.zero_mem _
  exact Submodule.smul_mem _ _ (hu i ⟨v,hv,h⟩)

/-- Nonorthogonality on the target gives a mixed product with nonzero scalar. -/
theorem span_of_cross {X : τ → Matrix ι ι ℂ} {Y : τ → Matrix ο ο ℂ}
    {f g : ι → ℂ} (h : Crosses Y (ProbeRows X f) (ProbeRows X g)) :
    vecMulVec (star f) g ∈ RowSpan X Y := by
  obtain ⟨u,v,hu,hv,hne⟩ := h
  have hm : (vecMulVec u f)ᴴ * vecMulVec v g ∈ RowSpan X Y :=
    Submodule.subset_span ⟨_,_,fits_probe hu,fits_probe hv,rfl⟩
  rw [conjTranspose_vecMulVec, vecMulVec_mul_vecMulVec, vecMulVec_smul] at hm
  simpa only [inv_smul_smul₀ hne] using (RowSpan X Y).smul_mem (star u ⬝ᵥ v)⁻¹ hm

variable [DecidableEq ι]

theorem covector_in_range {S : Submodule ℂ (ι → ℂ)} {v : ι → ℂ}
    (h : ∀ f : ι → ℂ, (∀ x ∈ S, f ⬝ᵥ x = 0) → f ⬝ᵥ v = 0) : v ∈ S := by
  apply (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff S v).mp
  intro φ hφ
  let f : ι → ℂ := fun i => φ (Pi.single i 1)
  have he : ∀ x : ι → ℂ, f ⬝ᵥ x = φ x := by
    intro x
    calc
      _ = φ (∑ i, x i • Pi.single i 1) := by
        simp [map_sum, f, dotProduct, mul_comm]
      _ = _ := by rw [← pi_eq_sum_univ']
  rw [← he]
  exact h f (fun x hx => (he x).trans ((Submodule.mem_dualAnnihilator _).mp hφ x hx))

theorem left_single_expansion (x : ι → ℂ) (j : ι) :
    vecMulVec x (Pi.single j 1) = ∑ i, x i • Matrix.single i j 1 := by
  ext i k
  simp [Matrix.sum_apply, single_apply, vecMulVec_apply, Pi.single_apply, ite_and]
  simp [eq_comm]

theorem right_single_expansion (x : ι → ℂ) (i : ι) :
    vecMulVec (Pi.single i 1) x = ∑ j, x j • Matrix.single i j 1 := by
  ext k j
  simp [Matrix.sum_apply, single_apply, vecMulVec_apply, Pi.single_apply, ite_and]
  simp [eq_comm]

/-- For a pair of orthogonal intersections, the identity belongs to any subspace
containing the rank-one terms that miss one of their prescribed labels.
The matrix of an annihilating functional is square-zero. -/
theorem one_of_orthogonal_pair (X : τ → Matrix ι ι ℂ) {S T : Set τ}
    (h : ¬ Crosses X S T) (W : Submodule ℂ (Matrix ι ι ℂ))
    (hp : ∀ f g, (¬ S ⊆ ProbeRows X f ∨ ¬ T ⊆ ProbeRows X g) →
      vecMulVec (star f) g ∈ W) : 1 ∈ W := by
  apply (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff W 1).mp
  intro φ hφ
  have hz := (Submodule.mem_dualAnnihilator _).mp hφ
  let H : Matrix ι ι ℂ := Matrix.of fun i j => φ (Matrix.single i j 1)
  have ha (j : ι) : InCommon X S (star (fun i => H i j)) := by
    intro k hk
    apply covector_in_range
    intro f hf
    have hn : ¬ S ⊆ ProbeRows X f := by
      intro he
      obtain ⟨v,hv,hne⟩ := he hk
      exact hne (hf v hv)
    have hm := hz _ (hp f (Pi.single j 1) (Or.inl hn))
    rw [left_single_expansion, map_sum] at hm
    simp only [map_smul,smul_eq_mul] at hm
    simpa [H, dotProduct, mul_comm] using congrArg star hm
  have hb (i : ι) : InCommon X T (fun j => H i j) := by
    intro k hk
    apply covector_in_range
    intro g hg
    have hn : ¬ T ⊆ ProbeRows X g := by
      intro he
      obtain ⟨v,hv,hne⟩ := he hk
      exact hne (hg v hv)
    have hm := hz _ (hp (Pi.single i 1) g (Or.inr hn))
    rw [Pi.star_single, star_one, right_single_expansion, map_sum] at hm
    simp only [map_smul,smul_eq_mul] at hm
    simpa [H, dotProduct] using hm
  have hnil : IsNilpotent H := by
    refine ⟨2, ?_⟩
    rw [pow_two]
    ext i j
    have he : star (star (fun k => H k j)) ⬝ᵥ (fun k => H i k) = 0 :=
      Classical.byContradiction fun hne => h ⟨_,_,ha j,hb i,hne⟩
    rw [star_star, dotProduct_comm] at he
    exact he
  rw [← Matrix.sum_single_one, map_sum]
  exact (Matrix.isNilpotent_trace_of_isNilpotent hnil).eq_zero

end QuantumCommon

