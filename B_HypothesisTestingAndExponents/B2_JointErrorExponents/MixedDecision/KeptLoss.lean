import KeptEdges

noncomputable section
namespace MultipleDecisions
open Matrix BlockDiagMemory Real
open scoped ComplexOrder MatrixOrder

variable {I H A : Type} [Fintype I] [LinearOrder I] [Fintype H]
  [Fintype A] [DecidableEq A]

omit [Fintype I] [DecidableEq A] in
theorem restricted_sum (g : A → I) (e : Edge I) (k : A → A → ℝ) :
    (∑ a : Selected g e, ∑ b : Selected g e, k a.val b.val) =
      ∑ a, ∑ b, if (g a = e.val.1 ∨ g a = e.val.2) ∧
        (g b = e.val.1 ∨ g b = e.val.2) then k a b else 0 := by
  rw [subset_sum _ (fun a => ∑ b : Selected g e, k a b.val)]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [subset_sum _ (k a)]
  split
  next h => simp [h]
  next h => simp [h]

omit [Fintype I] [Fintype A] in
theorem restricted_cross (V : Matrix H A ℂ) (g : A → I) (e : Edge I)
    (a b : Selected g e) :
    cross ((restrictedColumns V g e)ᴴ * restrictedColumns V g e) a b =
      cross (Vᴴ * V) a.val b.val := by
  simp only [cross,Matrix.sub_apply,restricted_entry,Matrix.one_apply,Subtype.val_inj]

omit [Fintype I] in
theorem restricted_deviation (V : Matrix H A ℂ) (g : A → I) (e : Edge I) :
    deviation ((restrictedColumns V g e)ᴴ * restrictedColumns V g e) ≤ deviation (Vᴴ * V) := by
  simp only [deviation,Fintype.sum_prod_type,restricted_cross]
  rw [restricted_sum g e (fun a b => cross (Vᴴ * V) a b ^ 2)]
  apply Real.sqrt_le_sqrt
  refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => ?_
  split
  · exact le_rfl
  exact sq_nonneg _

omit [Fintype I] in
theorem unique_edge {i j : I} (h : i ≠ j) :
    ∃! e : Edge I, (i = e.val.1 ∨ i = e.val.2) ∧ (j = e.val.1 ∨ j = e.val.2) := by
  rcases lt_or_gt_of_ne h with t|t
  · refine ⟨⟨(i,j),t⟩,by simp,?_⟩
    rintro ⟨⟨p,q⟩,h1⟩ h2
    simp only at h1 h2
    apply Subtype.ext
    change (p,q) = (i,j)
    grind
  refine ⟨⟨(j,i),t⟩,by simp,?_⟩
  rintro ⟨⟨p,q⟩,h1⟩ h2
  simp only at h1 h2
  apply Subtype.ext
  change (p,q) = (j,i)
  grind

omit [Fintype A] in
theorem once_term {G : Mat A} {g : A → I} (h : grouped G g) (v : A → ℝ) (a b : A) :
    (∑ e : Edge I, if (g a = e.val.1 ∨ g a = e.val.2) ∧
        (g b = e.val.1 ∨ g b = e.val.2) then gramTerm G v a b else 0) = gramTerm G v a b := by
  by_cases hg : g a = g b
  · simp [gramTerm,cross,h a b hg,Matrix.one_apply]
  obtain ⟨e,he,hu⟩ := unique_edge hg
  rw [Finset.sum_eq_single e]
  · rw [ite_eq_left he]
  · exact fun k _ ne => ite_eq_right fun hm => ne (hu k hm)
  simp

def edgeValue (V : Matrix H A ℂ) (v : A → ℝ) (g : A → I) (e : Edge I) :=
  gramSum ((restrictedColumns V g e)ᴴ * restrictedColumns V g e) (fun a => v a.val)

omit [Fintype I] in
theorem restricted_value (V : Matrix H A ℂ) (v : A → ℝ) (g : A → I) (e : Edge I) :
    edgeValue V v g e =
      (∑ a, ∑ b, if (g a = e.val.1 ∨ g a = e.val.2) ∧
        (g b = e.val.1 ∨ g b = e.val.2) then gramTerm (Vᴴ * V) v a b else 0) / 2 := by
  rw [← restricted_sum g e (gramTerm (Vᴴ * V) v)]
  simp only [edgeValue,gramSum,Fintype.sum_prod_type,gramTerm,restricted_cross]

theorem edge_recovery {V : Matrix H A ℂ} (v : A → ℝ) {g : A → I}
    (hg : grouped (Vᴴ * V) g) :
    ∑ e : Edge I, edgeValue V v g e = gramSum (Vᴴ * V) v := by
  simp only [restricted_value,← Finset.sum_div,gramSum,Fintype.sum_prod_type]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun b _ => once_term hg v a b

end MultipleDecisions
