import QuantumCommon.EdgeRegion

/-! Any partition of a finite family of prescribed common roots is
realized by commuting qutrits. Empty families and zero roots are allowed. -/
namespace QuantumCommon
open QCert BlockDiagMemory

theorem edge_seg_prod {ι : Type} (a b : ι → ℝ) (ha : ∀ i, 0 ≤ a i)
    (hb : ∀ i, 0 ≤ b i) (S : Finset ι) (s : ℝ) :
    ∏ i ∈ S, edgeSeg (a i) (b i) s =
      edgeSeg (∏ i ∈ S, a i) (∏ i ∈ S, b i) s := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [edgeSeg]
  | @insert i S hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi, Finset.prod_insert hi, ih]
    exact edge_seg_mul (ha i) (hb i) (Finset.prod_nonneg fun j _ => ha j)
      (Finset.prod_nonneg fun j _ => hb j) s

variable {ι : Type} [Fintype ι] [DecidableEq ι]

private theorem product_on (x : ι → ℝ) (S : Finset ι) :
    (∏ i, if i ∈ S then x i else 1) = ∏ i ∈ S, x i := by
  rw [← Finset.prod_filter]
  simp

theorem partition_model (x : ι → ℝ) (h : ∀ i, x i ∈ Set.Icc (0:ℝ) 1) (S : Finset ι) :
    ∃ A B : ι → Sq (Fin 3), (∀ i, IsQuantumState (A i)) ∧ (∀ i, IsQuantumState (B i)) ∧
      (∀ i, commonRoot (A i) (B i) = x i) ∧
      IsLeast ((fun s => ∏ i, commonProfile (A i) (B i) s) '' Set.Icc 0 1)
        (min (∏ i ∈ S, x i) (∏ i ∈ Sᶜ, x i)) := by
  let a := fun i => if i ∈ S then x i else 1
  let b := fun i => if i ∈ Sᶜ then x i else 1
  have h₁ : (1:ℝ) ∈ Set.Icc (0:ℝ) 1 := ⟨zero_le_one,le_rfl⟩
  have ha (i : ι) : a i ∈ Set.Icc (0:ℝ) 1 := by unfold a; split <;> first | exact h i | exact h₁
  have hb (i : ι) : b i ∈ Set.Icc (0:ℝ) 1 := by unfold b; split <;> first | exact h i | exact h₁
  refine ⟨fun i => crossLeft (a i), fun i => crossRight (b i),
    fun i => crossLeft_state (ha i), fun i => crossRight_state (hb i), ?_, ?_⟩
  · intro i
    rw [cross_root (ha i) (hb i)]
    by_cases hi : i ∈ S <;> simp [a,b,hi,(h i).2]
  · have he : (fun s => ∏ i, commonProfile (crossLeft (a i)) (crossRight (b i)) s) ''
        Set.Icc 0 1 = edgeSeg (∏ i ∈ S, x i) (∏ i ∈ Sᶜ, x i) '' Set.Icc 0 1 := by
      apply Set.image_congr
      intro s hs
      have hpa : (∏ i, a i) = ∏ i ∈ S, x i := product_on x S
      have hpb : (∏ i, b i) = ∏ i ∈ Sᶜ, x i := product_on x Sᶜ
      rw [← hpa, ← hpb, ← edge_seg_prod a b (fun i => (ha i).1) (fun i => (hb i).1)]
      exact Finset.prod_congr rfl fun i _ => cross_profile (ha i) (hb i) hs
    rw [he]
    exact edge_seg_min (Finset.prod_nonneg fun i _ => (h i).1)
      (Finset.prod_nonneg fun i _ => (h i).1)

end QuantumCommon