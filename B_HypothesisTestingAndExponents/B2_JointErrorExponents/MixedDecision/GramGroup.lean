import GramForm

noncomputable section
namespace MultipleDecisions
open Matrix BlockDiagMemory Real
open scoped ComplexOrder MatrixOrder

variable {I H A : Type} [Fintype I] [DecidableEq I] [Fintype H] [DecidableEq H]
  [DecidableEq A]

structure ColumnTest (g : A → I) where
  op : I → Mat A
  pos : ∀ i, (op i).PosSemidef
  orth : grouped (∑ i, op i) g

variable {g : A → I} (R : ColumnTest g)

def miss (a : A) := 1 - (R.op (g a) a a).re

theorem miss_sum (a : A) :
    miss R a = ∑ i, if g a = i then 0 else (R.op i a a).re := by
  have h := R.orth a a rfl
  rw [Matrix.sum_apply,ite_eq_left rfl] at h
  have hr : (∑ i, (R.op i a a).re) = 1 := by rw [← Complex.re_sum,h,Complex.one_re]
  rw [miss,← hr]
  calc
    _ = ∑ i, ((R.op i a a).re - if g a = i then (R.op i a a).re else 0) := by
      rw [Finset.sum_sub_distrib,Finset.sum_ite_eq,ite_eq_left (Finset.mem_univ _)]
    _ = _ := Finset.sum_congr rfl fun i _ => by split <;> simp

theorem miss_nonneg (a : A) : 0 ≤ miss R a := by
  rw [miss_sum]
  apply Finset.sum_nonneg
  intro i _
  split
  · exact le_rfl
  exact (Complex.nonneg_iff.mp (R.pos i).diag_nonneg).1

def entryTerm (w : A → ℝ) (a b : A) :=
  if g a = g b then 0 else w b * ‖R.op (g a) a b‖^2

variable [Fintype A]

theorem entry_total {w : A → ℝ} (hw : ∀ a, 0 < w a) (b : A) :
    ∑ a, entryTerm R w a b ≤ w b * miss R b := by
  rw [miss_sum,Finset.mul_sum,← Finset.sum_fiberwise Finset.univ g (fun a => entryTerm R w a b)]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Finset.sum_filter]
  by_cases e : g b = i
  · subst i
    simp only [entryTerm,mul_zero,↓reduceIte]
    refine le_of_eq ?_
    apply Finset.sum_eq_zero
    intro a _
    split <;> simp_all
  have hs : ((∑ j, R.op j) - R.op i).PosSemidef := by
    exact Matrix.nonneg_iff_posSemidef.mp (sub_nonneg.mpr
      (Finset.single_le_sum (fun j _ => (R.pos j).nonneg) (Finset.mem_univ _)))
  rw [ite_eq_right e]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (grouped_bessel R.orth i (R.pos i) hs b) (hw b).le)
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun a _ => ?_
  by_cases ha : g a = i
  · simp [entryTerm,ha,Ne.symm e]
  simp [ha]

theorem rest_bound (a b : A) (h : g a ≠ g b) :
    ‖(∑ i, R.op i) a b - (R.op (g a) a b + R.op (g b) a b)‖ ≤
      √(miss R a) * √(miss R b) := by
  let S := Finset.univ.erase (g a) |>.erase (g b)
  have he : (∑ i, R.op i) - (R.op (g a) + R.op (g b)) = ∑ i ∈ S, R.op i := by
    rw [← sub_sub,← Finset.sum_erase_eq_sub (Finset.mem_univ _),
      ← Finset.sum_erase_eq_sub (Finset.mem_erase.mpr ⟨Ne.symm h,Finset.mem_univ _⟩)]
  have hs : (∑ i ∈ S, R.op i).PosSemidef := Matrix.posSemidef_sum _ (fun i _ => R.pos i)
  have hd (c : A) (hc : g c ∉ S) : ((∑ i ∈ S, R.op i) c c).re ≤ miss R c := by
    rw [miss_sum,Matrix.sum_apply,Complex.re_sum]
    calc
      _ = ∑ i ∈ S, if g c = i then 0 else (R.op i c c).re := by
        refine Finset.sum_congr rfl fun i hi => ?_
        rw [ite_eq_right (show g c ≠ i from fun e => hc (e.symm ▸ hi))]
      _ ≤ _ := by
        apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        intro i _ _
        split
        · exact le_rfl
        exact (Complex.nonneg_iff.mp (R.pos i).diag_nonneg).1
  rw [← Matrix.add_apply,← Matrix.sub_apply,he]
  exact (gram_cauchy hs a b).trans (mul_le_mul
    (Real.sqrt_le_sqrt (hd a (by simp [S]))) (Real.sqrt_le_sqrt (hd b (by simp [S])))
    (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))

end MultipleDecisions
