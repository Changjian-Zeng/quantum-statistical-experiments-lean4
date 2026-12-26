import QuantumCommon.MaskPartition

/-! Intermediate joint minima are attained by increasing one endpoint
mass continuously on a chosen part of the family. -/
namespace QuantumCommon
open QCert BlockDiagMemory
variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem partition_interval (x : ι → ℝ) (h : ∀ i, x i ∈ Set.Icc (0:ℝ) 1) (S : Finset ι)
    {z : ℝ} (hl : (∏ i, x i) ≤ z)
    (hu : z ≤ min (∏ i ∈ S, x i) (∏ i ∈ Sᶜ, x i)) :
    ∃ A B : ι → Sq (Fin 3), (∀ i, IsQuantumState (A i)) ∧ (∀ i, IsQuantumState (B i)) ∧
      (∀ i, commonRoot (A i) (B i) = x i) ∧
      IsLeast ((fun s => ∏ i, commonProfile (A i) (B i) s) '' Set.Icc 0 1) z := by
  let a := fun i => if i ∈ S then x i else 1
  let b := fun (t : ℝ) i => if i ∈ S then max (x i) t else x i
  let F := fun t => ∏ i, b t i
  have hf : Continuous F := by
    have hcoord (i : ι) : Continuous (fun t => b t i) := by
      by_cases hi : i ∈ S
      · simp only [b,ite_eq_left hi]
        exact continuous_const.max continuous_id
      · simp only [b,ite_eq_right hi]
        exact continuous_const
    have hprod (T : Finset ι) : Continuous (fun t => ∏ i ∈ T, b t i) := by
      induction T using Finset.induction_on with
      | empty => simpa using (continuous_const : Continuous (fun _ : ℝ => (1 : ℝ)))
      | @insert j T hj ih =>
        simp only [Finset.prod_insert hj]
        exact (hcoord j).mul ih
    exact hprod Finset.univ
  have h₀ : F 0 = ∏ i, x i := by
    unfold F
    exact Finset.prod_congr rfl fun i _ => by simp [b,(h i).1]
  have h₁ : F 1 = ∏ i ∈ Sᶜ, x i := by
    have he : F 1 = ∏ i, if i ∈ Sᶜ then x i else 1 := by
      unfold F
      refine Finset.prod_congr rfl fun i _ => ?_
      by_cases hi : i ∈ S <;> simp [b,hi,(h i).2]
    rw [he, ← Finset.prod_filter]
    have e : Finset.univ.filter (fun i => i ∈ Sᶜ) = Sᶜ := by ext; simp
    rw [e]
  have hz : z ∈ Set.Icc (F 0) (F 1) := by
    rw [h₀,h₁]
    exact ⟨hl,(le_min_iff.mp hu).2⟩
  obtain ⟨t,ht,het⟩ := intermediate_value_Icc zero_le_one hf.continuousOn hz
  have ha (i : ι) : a i ∈ Set.Icc (0:ℝ) 1 := by
    unfold a
    split
    · exact h i
    · exact ⟨zero_le_one,le_rfl⟩
  have hb (i : ι) : b t i ∈ Set.Icc (0:ℝ) 1 := by
    unfold b
    split
    · exact ⟨le_max_of_le_left (h i).1,max_le (h i).2 ht.2⟩
    · exact h i
  refine ⟨fun i => crossLeft (a i), fun i => crossRight (b t i),
    fun i => crossLeft_state (ha i), fun i => crossRight_state (hb i), ?_, ?_⟩
  · intro i
    rw [cross_root (ha i) (hb i)]
    by_cases hi : i ∈ S <;> simp [a,b,hi,(h i).2]
  · have he : (fun s => ∏ i, commonProfile (crossLeft (a i)) (crossRight (b t i)) s) ''
        Set.Icc 0 1 = edgeSeg (∏ i, a i) (∏ i, b t i) '' Set.Icc 0 1 := by
      apply Set.image_congr
      intro s hs
      rw [← edge_seg_prod a (b t) (fun i => (ha i).1) (fun i => (hb i).1)]
      exact Finset.prod_congr rfl fun i _ => cross_profile (ha i) (hb i) hs
    have hpa : (∏ i, a i) = ∏ i ∈ S, x i := by
      unfold a
      rw [← Finset.prod_filter]
      simp
    have hpb : (∏ i, b t i) = z := het
    rw [he, hpa,hpb]
    have hm := edge_seg_min (show 0 ≤ ∏ i ∈ S, x i from
      Finset.prod_nonneg fun i _ => (h i).1)
      ((Finset.prod_nonneg fun i _ => (h i).1).trans hl)
    rwa [min_eq_right (le_min_iff.mp hu).1] at hm

end QuantumCommon