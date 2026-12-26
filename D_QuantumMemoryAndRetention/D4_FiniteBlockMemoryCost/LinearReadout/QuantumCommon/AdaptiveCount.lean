import QuantumCommon.AdaptiveDefs

noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped ComplexOrder MatrixOrder Kronecker
variable {k d a r : ℕ} {c : ℂ}

variable {F : Type} {δ : ℝ}

theorem adaptive_count (m : Fin d → Fin d → ℝ) (C : ℝ)
    (p q : Fin d → ℝ) (r : Fin d → Fin d)
    (hm : ∀ i j, 0 ≤ m i j) (hc : 0 < C) (hd : Antitone p) (he : Antitone q)
    (h : ∀ i, ¬ rowSparse m C i (r i)) (t : ℝ) :
    (∑ i, if t ≤ min (p i) (q (r i)) then (1:ℝ) else 0) ≤
      C * ∑ i, ∑ j, if t ≤ min (p i) (q j) then m i j else 0 := by
  let S := Finset.univ.filter (fun i => t ≤ min (p i) (q (r i)))
  let W i j := if t ≤ min (p i) (q j) then m i j else 0
  have hn (i j) : 0 ≤ W i j := by unfold W; split <;> first | exact hm i j | exact le_rfl
  have hs (i : Fin d) (hi : i ∈ S) := le_min_iff.mp (Finset.mem_filter.mp hi).2
  rw [← Finset.sum_filter]
  change ∑ _i ∈ S, (1:ℝ) ≤ C * ∑ i, ∑ j, W i j
  by_cases hn' : S.Nonempty
  · let a := S.min' hn'
    let b := S.max' hn'
    have ha : a ∈ S := Finset.min'_mem _ _
    have hb : b ∈ S := Finset.max'_mem _ _
    have hsub : S ⊆ Finset.Icc a b := fun i hi =>
      Finset.mem_Icc.mpr ⟨Finset.min'_le _ _ hi,Finset.le_max' _ _ hi⟩
    have hbnd : ((Finset.Icc a b).card:ℝ) ≤ C * prefixMass m b (r a) :=
      le_of_not_gt fun hh => h a ⟨b, Finset.min'_le _ _ hb, hh⟩
    have hw (i j : Fin d) (hi : i ∈ Finset.Iic b) (hj : j ∈ Finset.Iic (r a)) :
        m i j = W i j :=
      (ite_eq_left (le_min ((hs b hb).1.trans (hd (Finset.mem_Iic.mp hi)))
        ((hs a ha).2.trans (he (Finset.mem_Iic.mp hj))))).symm
    calc
      _ = (S.card:ℝ) := by simp
      _ ≤ ((Finset.Icc a b).card:ℝ) := by exact_mod_cast Finset.card_le_card hsub
      _ ≤ C * prefixMass m b (r a) := hbnd
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ hc.le
        unfold prefixMass
        refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.subset_univ (Finset.Iic b)) (fun i _ _ => Finset.sum_nonneg fun j _ => hn i j))
        refine Finset.sum_le_sum fun i hi => ?_
        rw [Finset.sum_congr rfl (fun j hj => hw i j hi hj)]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun j _ _ => hn i j)
  · rw [Finset.not_nonempty_iff_eq_empty.mp hn', Finset.sum_empty]
    exact mul_nonneg hc.le (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => hn i j)

end QuantumCommon
