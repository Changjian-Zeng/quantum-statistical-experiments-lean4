import QuantumCommon.SpanRigid

/-! Geometry within one side of a minimal obstruction of size 2r.
Each side is a collection of hyperplanes in a common (r+1)-space.
The two common spaces are not required to coincide. -/
namespace QuantumCommon
open Matrix Module
variable {τ ι ο : Type} [Fintype τ] [Fintype ι] [DecidableEq ι] [Fintype ο]
    {X : τ → Matrix ι ι ℂ} {Y : τ → Matrix ο ο ℂ} {r : ℕ}
    {U : Set τ}

omit [Fintype τ] in
theorem joint_union (Y : τ → Matrix ο ο ℂ) (A B : Set τ) :
    jointSpace Y (A ∪ B) = jointSpace Y A ⊓ jointSpace Y B := by
  apply le_antisymm
  · exact le_inf (joint_mono Y Set.subset_union_left) (joint_mono Y Set.subset_union_right)
  · intro v hv i hi
    exact hi.elim (fun ha => hv.1 i ha) (fun hb => hv.2 i hb)

omit [Fintype τ] in
theorem joint_single (Y : τ → Matrix ο ο ℂ) (i : τ) :
    jointSpace Y {i} = LinearMap.range (Y i).mulVecLin := by
  ext v
  change InCommon Y {i} v ↔ _
  simp [InCommon]

theorem joint_sup_of_overlap
    (hf : ∀ A ⊆ U, A.Nonempty → A.ncard + finrank ℂ (jointSpace Y A) = r+1)
    {A B : Set τ} (ha : A ⊆ U) (hb : B ⊆ U) (hne : (A ∩ B).Nonempty) :
    jointSpace Y A ⊔ jointSpace Y B = jointSpace Y (A ∩ B) := by
  apply Submodule.eq_of_le_of_finrank_eq (sup_le (joint_mono Y Set.inter_subset_left)
    (joint_mono Y Set.inter_subset_right))
  obtain ⟨i,hia,hib⟩ := hne
  have h1 := hf A ha ⟨i,hia⟩
  have h2 := hf B hb ⟨i,hib⟩
  have h3 := hf _ (Set.union_subset ha hb) ⟨i,Or.inl hia⟩
  have h4 := hf (A ∩ B) (Set.inter_subset_left.trans ha) ⟨i,hia,hib⟩
  have h5 := Set.ncard_union_add_ncard_inter A B
  have h6 := Submodule.finrank_sup_add_finrank_inf_eq (jointSpace Y A) (jointSpace Y B)
  rw [← joint_union] at h6
  omega

/-- Any two distinct row supports on the same side span all rows on that side. -/
theorem joint_pair_spans
    (hf : ∀ A ⊆ U, A.Nonempty → A.ncard + finrank ℂ (jointSpace Y A) = r+1)
    {i j : τ} (hi : i ∈ U) (hj : j ∈ U) (hne : i ≠ j) :
    finrank ℂ ↥(jointSpace Y {i} ⊔ jointSpace Y {j}) = r+1 ∧
      ∀ k ∈ U, jointSpace Y {k} ≤ jointSpace Y {i} ⊔ jointSpace Y {j} := by
  constructor
  · have h1 := hf _ (Set.singleton_subset_iff.mpr hi) (Set.singleton_nonempty i)
    have h2 := hf _ (Set.singleton_subset_iff.mpr hj) (Set.singleton_nonempty j)
    have h3 := hf _ (Set.insert_subset hi (Set.singleton_subset_iff.mpr hj)) ⟨i,by simp⟩
    rw [Set.ncard_singleton] at h1 h2
    rw [Set.ncard_pair hne] at h3
    have h4 := Submodule.finrank_sup_add_finrank_inf_eq (jointSpace Y {i}) (jointSpace Y {j})
    rw [← joint_union,Set.singleton_union] at h4
    omega
  · intro k hk
    have he : ({i,k} : Set τ) ∩ {j,k} = {k} := by
      ext l
      simp only [Set.mem_inter_iff,Set.mem_insert_iff,Set.mem_singleton_iff]
      grind
    have h := joint_sup_of_overlap hf
      (Set.insert_subset hi (Set.singleton_subset_iff.mpr hk))
      (Set.insert_subset hj (Set.singleton_subset_iff.mpr hk))
      ⟨k,by simp⟩
    rw [he] at h
    rw [← h]
    exact sup_le_sup (joint_mono Y (Set.singleton_subset_iff.mpr (Set.mem_insert i _)))
      (joint_mono Y (Set.singleton_subset_iff.mpr (Set.mem_insert j _)))

/-- An ambient space for one side of the obstruction. -/
theorem joint_hull_exists
    (hf : ∀ A ⊆ U, A.Nonempty → A.ncard + finrank ℂ (jointSpace Y A) = r+1)
    (hu : 1 < U.ncard) :
    ∃ M : Submodule ℂ (ο → ℂ), finrank ℂ M = r+1 ∧
      ∀ i ∈ U, LinearMap.range (Y i).mulVecLin ≤ M := by
  obtain ⟨i,hi,j,hj,hij⟩ := Set.one_lt_ncard_iff_nontrivial.mp hu
  obtain ⟨h1,h2⟩ := joint_pair_spans hf hi hj hij
  exact ⟨_,h1,fun k hk => by rw [← joint_single];exact h2 k hk⟩

/-- A complete intersection description of one side, including the empty
intersection inside the ambient space M and the inclusion order on subsets. -/
def HyperplaneSide (Y : τ → Matrix ο ο ℂ) (U : Set τ) (r : ℕ) (M : Submodule ℂ (ο → ℂ)) : Prop :=
  finrank ℂ M = r+1 ∧
  (∀ i ∈ U, LinearMap.range (Y i).mulVecLin ≤ M) ∧
  (∀ A ⊆ U, A.ncard + finrank ℂ ↥(M ⊓ jointSpace Y A) = r+1) ∧
  (∀ A ⊆ U, ∀ B ⊆ U,
    (M ⊓ jointSpace Y A) ⊔ (M ⊓ jointSpace Y B) = M ⊓ jointSpace Y (A ∩ B)) ∧
  (∀ A ⊆ U, ∀ B ⊆ U,
    (M ⊓ jointSpace Y A) ⊓ (M ⊓ jointSpace Y B) = M ⊓ jointSpace Y (A ∪ B)) ∧
  (∀ A ⊆ U, ∀ B ⊆ U, (M ⊓ jointSpace Y B ≤ M ⊓ jointSpace Y A) ↔ A ⊆ B)

theorem hyperplane_side_of_flag
    (hf : ∀ A ⊆ U, A.Nonempty → A.ncard + finrank ℂ (jointSpace Y A) = r+1)
    (hu : 1 < U.ncard) :
    ∃ M, HyperplaneSide Y U r M := by
  obtain ⟨M,hM,hU⟩ := joint_hull_exists hf hu
  have hdim (A : Set τ) (ha : A ⊆ U) :
      A.ncard + finrank ℂ ↥(M ⊓ jointSpace Y A) = r+1 := by
    rcases Set.eq_empty_or_nonempty A with rfl|⟨i,hi⟩
    · have he : M ≤ jointSpace Y ∅ := fun _ _ _ hi => False.elim hi
      rw [inf_eq_left.mpr he,Set.ncard_empty,zero_add,hM]
    · have he : jointSpace Y A ≤ M :=
        (joint_mono Y (Set.singleton_subset_iff.mpr hi)).trans
          (by rw [joint_single];exact hU i (ha hi))
      rw [inf_eq_right.mpr he]
      exact hf A ha ⟨i,hi⟩
  have hinf (A B : Set τ) :
      (M ⊓ jointSpace Y A) ⊓ (M ⊓ jointSpace Y B) = M ⊓ jointSpace Y (A ∪ B) := by
    rw [joint_union]
    exact inf_inf_inf_comm M (jointSpace Y A) M (jointSpace Y B) |>.trans (by rw [inf_idem])
  refine ⟨M,hM,hU,hdim,?_,fun A _ B _ => hinf A B,?_⟩
  · intro A ha B hb
    apply Submodule.eq_of_le_of_finrank_eq (sup_le
      (inf_le_inf_left _ (joint_mono Y Set.inter_subset_left))
      (inf_le_inf_left _ (joint_mono Y Set.inter_subset_right)))
    have h1 := hdim A ha
    have h2 := hdim B hb
    have h3 := hdim _ (Set.union_subset ha hb)
    have h4 := hdim (A ∩ B) (Set.inter_subset_left.trans ha)
    have h5 := Set.ncard_union_add_ncard_inter A B
    have h6 := Submodule.finrank_sup_add_finrank_inf_eq (M ⊓ jointSpace Y A) (M ⊓ jointSpace Y B)
    rw [hinf] at h6
    omega
  · intro A ha B hb
    refine ⟨fun h => ?_,fun hs => inf_le_inf_left _ (joint_mono Y hs)⟩
    have h1 := hdim B hb
    have h2 := hdim _ (Set.union_subset ha hb)
    rw [← hinf,inf_eq_right.mpr h] at h2
    have he : B = A ∪ B := Set.eq_of_subset_of_ncard_le Set.subset_union_right (by omega)
    exact Set.subset_union_left.trans he.ge

variable [DecidableEq ο]

/-- Each target side is a Boolean arrangement of hyperplanes in an
(r+1)-dimensional space. The two total intersections are orthogonal lines. -/
theorem critical_geometry (h : CriticalFamily X Y) (hr : ∀ i, (Y i).rank ≤ r)
    (h2 : 2 ≤ r) (hc : Fintype.card τ = 2*r) :
    ∃ U V : Set τ, ∃ M N : Submodule ℂ (ο → ℂ),
      U ∪ V = Set.univ ∧ Disjoint U V ∧ U.ncard = r ∧ V.ncard = r ∧
      Crosses X U V ∧ ¬ Crosses Y U V ∧
      finrank ℂ (jointSpace Y U) = 1 ∧ finrank ℂ (jointSpace Y V) = 1 ∧
      (∀ i, (Y i).rank = r) ∧ HyperplaneSide Y U r M ∧ HyperplaneSide Y V r N := by
  obtain ⟨U,V,hcov,hd,hu,hv,hx,hy,hU,hV⟩ := critical_rigidity h hr h2 hc
  obtain ⟨M,hM⟩ := hyperplane_side_of_flag hU (by omega)
  obtain ⟨N,hN⟩ := hyperplane_side_of_flag hV (by omega)
  have h1 := hU _ Set.Subset.rfl (Set.one_lt_ncard_iff_nontrivial.mp (by omega)).nonempty
  have h2' := hV _ Set.Subset.rfl (Set.one_lt_ncard_iff_nontrivial.mp (by omega)).nonempty
  exact ⟨U,V,M,N,hcov,hd,hu,hv,hx,hy,by omega,by omega,critical_rank_exact h hr h2 hc,hM,hN⟩

end QuantumCommon
