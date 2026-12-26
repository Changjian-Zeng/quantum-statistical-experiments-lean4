import QuantumCommon.MaskSparse

/-! Except for at most one index, one common row and column vanish in
the two diagonal qutrit states. The location can depend on the index. -/
namespace QuantumCommon
open Matrix QCert BlockDiagMemory
variable {ι : Type} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
theorem edge_family_min {a b : ι → ℝ} (ha : ∀ i, a i ∈ Set.Icc (0:ℝ) 1)
    (hb : ∀ i, b i ∈ Set.Icc (0:ℝ) 1) {z : ℝ}
    (hm : min (∏ i, a i) (∏ i, b i) = z) (f : ι → ℝ → ℝ)
    (he : ∀ i, ∀ s ∈ Set.Icc (0:ℝ) 1, f i s = edgeSeg (a i) (b i) s) :
    IsLeast ((fun s => ∏ i, f i s) '' Set.Icc 0 1) z := by
  have hi : (fun s => ∏ i, f i s) '' Set.Icc 0 1 =
      edgeSeg (∏ i, a i) (∏ i, b i) '' Set.Icc 0 1 := by
    apply Set.image_congr
    intro s hs
    rw [← edge_seg_prod a b (fun i => (ha i).1) (fun i => (hb i).1)]
    exact Finset.prod_congr rfl fun i _ => he i s hs
  rw [hi,← hm]
  exact edge_seg_min (Finset.prod_nonneg fun i _ => (ha i).1)
    (Finset.prod_nonneg fun i _ => (hb i).1)

theorem sparse_partition_model (x : ι → ℝ) (h : ∀ i, x i ∈ Set.Icc (0:ℝ) 1) (S : Finset ι)
    {z : ℝ} (hl : (∏ i, x i) ≤ z)
    (hu : z ≤ min (∏ i ∈ S, x i) (∏ i ∈ Sᶜ, x i)) :
    ∃ (a b : ι → ℝ) (E : Finset ι), E.card ≤ 1 ∧
      (∀ i, IsQuantumState (crossLeft (a i))) ∧ (∀ i, IsQuantumState (crossRight (b i))) ∧
      (∀ i, commonRoot (crossLeft (a i)) (crossRight (b i)) = x i) ∧
      (∀ i, i ∉ E → (a i = 1 ∨ b i = 1) ∧ ∃ k : Fin 3, ∀ j,
        crossLeft (a i) k j = 0 ∧ crossRight (b i) k j = 0 ∧
        crossLeft (a i) j k = 0 ∧ crossRight (b i) j k = 0) ∧
      IsLeast ((fun s => ∏ i, commonProfile (crossLeft (a i)) (crossRight (b i)) s)
        '' Set.Icc 0 1) z := by
  obtain ⟨a,b,E,hE,ha,hb,hm,ho,hp⟩ := sparse_partition x h S hl hu
  refine ⟨a,b,E,hE,fun i => crossLeft_state (ha i),fun i => crossRight_state (hb i),
    fun i => (cross_root (ha i) (hb i)).trans (hm i),?_,?_⟩
  · intro i hi
    refine ⟨ho i hi,?_⟩
    rcases ho i hi with ht | ht
    · refine ⟨1,fun j => ?_⟩
      fin_cases j <;> simp [crossLeft,crossRight,ht]
    · refine ⟨2,fun j => ?_⟩
      fin_cases j <;> simp [crossLeft,crossRight,ht]
  · exact edge_family_min ha hb hp (fun i => commonProfile (crossLeft (a i)) (crossRight (b i)))
      (fun i _ hs => cross_profile (ha i) (hb i) hs)

end QuantumCommon