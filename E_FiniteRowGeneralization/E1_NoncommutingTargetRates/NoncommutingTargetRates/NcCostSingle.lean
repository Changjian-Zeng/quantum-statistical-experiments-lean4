import NcCost

namespace NoncommutingTargetRates

open Finset Matrix

variable {m : ℕ} {D I O P : Type}
    [DecidableEq D] [DecidableEq I] [DecidableEq O] [DecidableEq P]

def LetterCost (M : ℝ) (F : Matrix (D × D) (D × D) ℂ) (b : ℝ) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (c : ι → ℂ) (a : ι → Letter D),
    F = ∑ i, c i • LetterMat (a i) ∧ (∑ i, ‖c i‖ * LetterWeight M (a i)) ≤ b

variable {M b d : ℝ} {F G : Matrix (D × D) (D × D) ℂ}

theorem LetterCost.atom (M : ℝ) (a : Letter D) :
    LetterCost M (LetterMat a) (LetterWeight M a) :=
  ⟨Unit,inferInstance,fun _ => 1,fun _ => a,by simp,by simp⟩

theorem LetterCost.one : LetterCost M (1 : Matrix (D × D) (D × D) ℂ) 1 :=
  LetterCost.atom M (.inl ())

theorem LetterCost.mono (hf : LetterCost M F b) (h : b ≤ d) : LetterCost M F d := by
  obtain ⟨ι,_,c,a,ha,hb⟩ := hf
  exact ⟨ι,inferInstance,c,a,ha,hb.trans h⟩

theorem LetterCost.add (hf : LetterCost M F b) (hg : LetterCost M G d) :
    LetterCost M (F+G) (b+d) := by
  obtain ⟨ι,_,c,a,ha,hb⟩ := hf
  obtain ⟨κ,_,u,v,hu,hv⟩ := hg
  refine ⟨ι ⊕ κ,inferInstance,Sum.elim c u,Sum.elim a v,?_,?_⟩
  · simp only [Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,ha,hu]
  · simpa only [Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr] using add_le_add hb hv

theorem LetterCost.smul (hf : LetterCost M F b) (z : ℂ) :
    LetterCost M (z • F) (‖z‖ * b) := by
  obtain ⟨ι,_,c,a,ha,hb⟩ := hf
  refine ⟨ι,inferInstance,fun i => z*c i,a,?_,?_⟩
  · simp only [ha,Finset.smul_sum,smul_smul]
  · simpa only [norm_mul,mul_assoc,Finset.mul_sum] using
      mul_le_mul_of_nonneg_left hb (norm_nonneg z)

theorem LetterCost.entry [Fintype D] (h : 1 ≤ M) (he : ∀ x y, ‖F x y‖ ≤ b) :
    LetterCost M F (b * (Fintype.card D:ℝ)^4 * M) := by
  let c (i : (D × D) × (D × D)) := F i.1 i.2
  let a (i : (D × D) × (D × D)) : Letter D := .inr i
  refine ⟨(D × D) × (D × D),inferInstance,c,a,?_,?_⟩
  · rw [Fintype.sum_prod_type]
    refine (Matrix.matrix_eq_sum_single F).trans ?_
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    ext x y
    simp [c,a,Matrix.single_apply]
  · have hh (i : (D × D) × (D × D)) : ‖c i‖ * LetterWeight M (a i) ≤ b * M :=
      mul_le_mul_of_nonneg_right (he _ _) (zero_le_one.trans h)
    refine (sum_le_sum fun i _ => hh i).trans ?_
    rw [sum_const,card_univ,nsmul_eq_mul]
    simp only [Fintype.card_prod,Nat.cast_mul]
    exact le_of_eq (by ring)

end NoncommutingTargetRates
