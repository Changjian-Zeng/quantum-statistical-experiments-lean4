import QuantumCommon.ArcTaylorOrbitProj

/-! Orthogonal invariant layers resolve the identity, including when
some eigenvalues are repeated or some layers vanish. -/
noncomputable section
namespace QuantumCommon
open Matrix QCert
open scoped ComplexOrder
set_option maxHeartbeats 900000
variable {I : Type} [Fintype I] [DecidableEq I]
  {S : StarSubalgebra ℂ (Sq I)} {D : Sq I} {hd : D.PosSemidef} {s t : ℝ}
  {W : Submodule ℂ (I → ℂ)}

theorem arcOrbitLayer_commute {M : Sq I} (hm : M ∈ S) (hd : D.PosSemidef) (t : ℝ) :
    Commute (arcOrbitProj (arcOrbitLayer S hd t)) M :=
  arcOrbitProj_commute (fun _ h _ hv => arcOrbitLayer_mem h hv) hm

theorem arcOrbitLayer_perp (hne : s ≠ t) {v : I → ℂ} (hv : v ∈ arcOrbitLayer S hd t) :
    v ∈ arcOrbitPerp (arcOrbitLayer S hd s) := by
  intro u hu
  rcases lt_or_gt_of_ne hne with h|h
  · rw [star_dotProduct,arcOrbitLayer_orthogonal h hv hu,star_zero]
  · exact arcOrbitLayer_orthogonal h hu hv

theorem arcOrbitLayer_mul_zero (S : StarSubalgebra ℂ (Sq I)) (hd : D.PosSemidef)
    (hne : s ≠ t) :
    arcOrbitProj (arcOrbitLayer S hd s) * arcOrbitProj (arcOrbitLayer S hd t) = 0 := by
  apply Matrix.ext_of_mulVec_single
  intro i
  rw [← Matrix.mulVec_mulVec,Matrix.zero_mulVec]
  exact arcOrbitProj_zero (arcOrbitLayer_perp hne (arcOrbitProj_mem _ _))

private theorem arcOrbitHigh_below {u : Set ℝ}
    (h : ∀ i, hd.1.eigenvalues i ∈ u → arcOrbitHigh S hd (Set.Ici (hd.1.eigenvalues i)) ≤ W) :
    arcOrbitHigh S hd u ≤ W := by
  classical
  let d := hd.1.eigenvalues
  let k := Finset.univ.filter fun i => d i ∈ u
  by_cases hk : k.Nonempty
  · obtain ⟨i,hi,hmin⟩ := k.exists_min_image d hk
    refine le_trans ?_ (h i (Finset.mem_filter.mp hi).2)
    apply arcOrbitHull_mono
    apply Submodule.span_mono
    rintro _ ⟨j,rfl⟩
    exact ⟨⟨j.val,hmin _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,j.property⟩)⟩,rfl⟩
  · have he : arcOrbitSpec hd u ≤ ⊥ := by
      apply Submodule.span_le.mpr
      rintro _ ⟨i,rfl⟩
      exact (hk ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,i.property⟩⟩).elim
    refine le_trans (b := ⊥) ?_ bot_le
    apply arcOrbitHull_min he
    intro M _ v hv
    rw [show v = 0 from hv,Matrix.mulVec_zero]
    exact Submodule.zero_mem _

theorem arcOrbitLayer_span
    (h : ∀ t ∈ Finset.univ.image hd.1.eigenvalues, arcOrbitLayer S hd t ≤ W) :
    W = ⊤ := by
  classical
  let d := hd.1.eigenvalues
  let H := fun i => arcOrbitHigh S hd (Set.Ici (d i))
  have hi : ∀ i, H i ≤ W := by
    by_contra! he
    let k := Finset.univ.filter fun i => ¬ H i ≤ W
    have hk : k.Nonempty := by
      obtain ⟨i,hi⟩ := he
      exact ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩⟩
    obtain ⟨i,hm,hmax⟩ := k.exists_max_image d hk
    let V := arcOrbitHigh S hd (Set.Ioi (d i))
    have hv : V ≤ W := by
      apply arcOrbitHigh_below
      intro j hj
      by_contra hj'
      exact (not_lt_of_ge (hmax j (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj'⟩))) hj
    have hv' : V ≤ H i := arcOrbitHigh_mono S hd Set.Ioi_subset_Ici_self
    apply (Finset.mem_filter.mp hm).2
    intro v hvi
    have hu := arcOrbitProj_mem V v
    have hl : v - arcOrbitProj V *ᵥ v ∈ arcOrbitLayer S hd (d i) :=
      ⟨(H i).sub_mem hvi (hv' hu),arcOrbitProj_sub V v⟩
    have hw := h (d i) (Finset.mem_image_of_mem _ (Finset.mem_univ i)) hl
    simpa only [sub_add_cancel] using W.add_mem hw (hv hu)
  let U : Sq I := hd.1.eigenvectorUnitary
  have hu : U * Uᴴ = 1 := Unitary.coe_mul_star_self hd.1.eigenvectorUnitary
  have hcol : LinearMap.range U.mulVecLin ≤ W := by
    rw [Matrix.range_mulVecLin]
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact hi i (arcOrbitHigh_col S hd (s := Set.Ici (d i)) (le_refl (d i)))
  apply top_unique
  intro v _
  apply hcol
  exact ⟨Uᴴ *ᵥ v,by rw [Matrix.mulVecLin_apply,Matrix.mulVec_mulVec,hu,Matrix.one_mulVec]⟩

theorem arcOrbitLayer_sum (S : StarSubalgebra ℂ (Sq I)) (hd : D.PosSemidef) :
    ∑ t ∈ Finset.univ.image hd.1.eigenvalues, arcOrbitProj (arcOrbitLayer S hd t) = 1 := by
  let k := Finset.univ.image hd.1.eigenvalues
  let A := ∑ t ∈ k, arcOrbitProj (arcOrbitLayer S hd t)
  have he : LinearMap.ker (A-1).mulVecLin = ⊤ := by
    apply arcOrbitLayer_span (S := S) (hd := hd)
    intro t ht v hv
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply,Matrix.sub_mulVec,
      Matrix.one_mulVec,sub_eq_zero]
    unfold A
    rw [Matrix.sum_mulVec,Finset.sum_eq_single_of_mem t ht]
    · exact arcOrbitProj_fix hv
    · intro s _ hst
      exact arcOrbitProj_zero (arcOrbitLayer_perp hst hv)
  apply sub_eq_zero.mp
  apply Matrix.ext_of_mulVec_single
  intro i
  rw [Matrix.zero_mulVec]
  exact LinearMap.mem_ker.mp (show Pi.single i 1 ∈ LinearMap.ker (A-1).mulVecLin by
    rw [he]; exact Submodule.mem_top)

end QuantumCommon
