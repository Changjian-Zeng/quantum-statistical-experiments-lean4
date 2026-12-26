import KeptLoss

noncomputable section
namespace MultipleDecisions
open Matrix BlockDiagMemory Real
open scoped ComplexOrder MatrixOrder

variable {I H A B : Type} [Fintype I] [LinearOrder I] [Fintype H] [DecidableEq H]
  [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]

def joinedColumns (V : Matrix H A ℂ) (U : Matrix H B ℂ) : Matrix H (A ⊕ B) ℂ :=
  Matrix.of fun i => Sum.elim (V i) (U i)

def commonFloor (a b : B → ℝ) := ∑ k, min (a k) (b k)

def preferred (e : B → Edge I) (a b : B → ℝ) (k : B) : I :=
  if b k ≤ a k then (e k).val.1 else (e k).val.2

def mergedLabel (g : A → I) (e : B → Edge I) (a b : B → ℝ) :=
  Sum.elim g (preferred e a b)

def mergedWeight (v : A → ℝ) (a b : B → ℝ) :=
  Sum.elim v (fun k => max (a k) (b k))

def combinedLoss (M : Test I H) (V : Matrix H A ℂ) (g : A → I) (v : A → ℝ)
    (U : Matrix H B ℂ) (e : B → Edge I) (a b : B → ℝ) :=
  columnLoss M V g v + (columnLoss M U (fun k => (e k).val.1) a +
    columnLoss M U (fun k => (e k).val.2) b)

theorem two_misses {a b p q : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hp : 0 ≤ p)
    (hq : 0 ≤ q) (hs : p+q ≤ 1) :
    min a b ≤ a*(1-p)+b*(1-q) ∧
    a*(1-p)+b*(1-q) ≤ min a b + max a b * (1 - if b ≤ a then p else q) := by
  by_cases h : b ≤ a
  · rw [min_eq_right h,max_eq_left h,ite_eq_left h]
    constructor
    · nlinarith [mul_nonneg hb (sub_nonneg.mpr hs),
        mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ 1-p by linarith)]
    · nlinarith
  rw [min_eq_left (le_of_not_ge h),max_eq_right (le_of_not_ge h),ite_eq_right h]
  constructor
  · nlinarith [mul_nonneg ha (sub_nonneg.mpr hs),
      mul_nonneg (sub_nonneg.mpr (le_of_not_ge h)) (show 0 ≤ 1-q by linarith)]
  · nlinarith

omit [Fintype B] [DecidableEq B] in
theorem two_entries (M : Test I H) (U : Matrix H B ℂ) (k : B)
    (hu : ((Uᴴ * U) k k).re = 1) {i j : I} (h : i ≠ j) :
    let p := ((Uᴴ * M.op i * U) k k).re
    let q := ((Uᴴ * M.op j * U) k k).re
    0 ≤ p ∧ 0 ≤ q ∧ p+q ≤ 1 := by
  let f := fun l => ((Uᴴ * M.op l * U) k k).re
  have hf (l) : 0 ≤ f l :=
    (Complex.nonneg_iff.mp ((M.pos l).conjTranspose_mul_mul_same U).diag_nonneg).1
  have hs : ∑ l, f l = 1 := by
    unfold f
    rw [← Complex.re_sum,← Matrix.sum_apply,← Matrix.sum_mul,← Matrix.mul_sum,
      M.total,Matrix.mul_one,hu]
  refine ⟨hf i,hf j,?_⟩
  have hh : ∑ l ∈ ({i,j} : Finset I), f l ≤ 1 := by
    rw [← hs]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun l _ _ => hf l)
  simpa only [Finset.sum_pair h] using hh

omit [LinearOrder I] [DecidableEq A] [DecidableEq B] in
theorem appended_loss (M : Test I H) (V : Matrix H A ℂ) (U : Matrix H B ℂ)
    (g : A → I) (f : B → I) (v : A → ℝ) (w : B → ℝ) :
    columnLoss M (joinedColumns V U) (Sum.elim g f) (Sum.elim v w) =
      columnLoss M V g v + columnLoss M U f w := by
  simp only [columnLoss,Fintype.sum_sum_type,Matrix.mul_apply,conjTranspose_apply,
    joinedColumns,Matrix.of_apply,Sum.elim_inl,Sum.elim_inr]

variable {V : Matrix H A ℂ} {U : Matrix H B ℂ} {g : A → I} {v : A → ℝ}
  {e : B → Edge I} {a b : B → ℝ}

omit [DecidableEq A] [DecidableEq B] in
theorem combined_bounds (M : Test I H) (V : Matrix H A ℂ) (g : A → I) (v : A → ℝ)
    (e : B → Edge I) (hu : ∀ k, ((Uᴴ * U) k k).re = 1)
    (ha : ∀ k, 0 ≤ a k) (hb : ∀ k, 0 ≤ b k) :
    commonFloor a b + columnLoss M V g v ≤ combinedLoss M V g v U e a b ∧
    combinedLoss M V g v U e a b ≤ commonFloor a b +
      columnLoss M (joinedColumns V U) (mergedLabel g e a b) (mergedWeight v a b) := by
  let m := fun i k => ((Uᴴ * M.op i * U) k k).re
  let t := fun k => a k * (1-m (e k).val.1 k) + b k * (1-m (e k).val.2 k)
  let f := fun k => max (a k) (b k) * (1-m (preferred e a b k) k)
  have h (k) : min (a k) (b k) ≤ t k ∧ t k ≤ min (a k) (b k) + f k := by
    obtain ⟨hp,hq,hs⟩ := two_entries M U k (hu k) (e k).property.ne
    have ht := two_misses (ha k) (hb k) hp hq hs
    unfold t f m preferred
    by_cases hba : b k ≤ a k <;> simpa only [hba,↓reduceIte] using ht
  have lo : commonFloor a b ≤ ∑ k, t k := Finset.sum_le_sum fun k _ => (h k).1
  have hi : ∑ k, t k ≤ commonFloor a b + ∑ k, f k := by
    rw [commonFloor,← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun k _ => (h k).2
  have ht : combinedLoss M V g v U e a b = columnLoss M V g v + ∑ k, t k := by
    simp only [combinedLoss,columnLoss,t,m,Finset.sum_add_distrib]
  rw [ht,mergedLabel,mergedWeight,appended_loss]
  change _ ∧ _ ≤ commonFloor a b + (columnLoss M V g v + ∑ k, f k)
  constructor <;> linarith


omit [Fintype I] [LinearOrder I] [DecidableEq H] [DecidableEq A] [DecidableEq B]
    [Fintype A] [Fintype B] in
theorem joined_diagonal (hv : ∀ x, ((Vᴴ * V) x x).re = 1)
    (hu : ∀ k, ((Uᴴ * U) k k).re = 1) (c : A ⊕ B) :
    (((joinedColumns V U)ᴴ * joinedColumns V U) c c).re = 1 := by
  cases c with
  | inl x => simpa only [Matrix.mul_apply,conjTranspose_apply,joinedColumns,
      Matrix.of_apply,Sum.elim_inl] using hv x
  | inr k => simpa only [Matrix.mul_apply,conjTranspose_apply,joinedColumns,
      Matrix.of_apply,Sum.elim_inr] using hu k

theorem merged_bounds [Nonempty I] (e : B → Edge I) (hg : grouped (Vᴴ * V) g)
    (hv : ∀ x, 0 < v x) (hu : ∀ k, ((Uᴴ * U) k k).re = 1)
    (ha : ∀ k, 0 < a k) (hb : ∀ k, 0 < b k)
    (hd : deviation ((joinedColumns V U)ᴴ * joinedColumns V U) < 1/4) :
    let G := (joinedColumns V U)ᴴ * joinedColumns V U
    (∀ M : Test I H, commonFloor a b + (1-deviation (Vᴴ * V)) * gramSum (Vᴴ * V) v ≤
      combinedLoss M V g v U e a b) ∧
    (∃ M : Test I H, combinedLoss M V g v U e a b ≤ commonFloor a b +
      (1+16*deviation G) * gramSum G (mergedWeight v a b)) := by
  have hi (x) : ((Vᴴ * V) x x).re = 1 := by rw [hg x x rfl]; simp
  have hw : ∀ c, 0 < mergedWeight v a b c := by
    rintro (x|k)
    · exact hv x
    · exact (ha k).trans_le (le_max_left _ _)
  have h (M : Test I H) := combined_bounds M V g v e hu (fun k => (ha k).le)
    (fun k => (hb k).le)
  obtain ⟨M,_,hm⟩ := povm_gram_upper (mergedLabel g e a b) _ (joined_diagonal hi hu) hw hd
  exact ⟨fun N => (add_le_add_right (povm_gram_lower N V hg hv).2.2.1 _).trans (h N).1,
    ⟨M,(h M).2.trans (add_le_add_right hm _)⟩⟩

omit [DecidableEq B] [Fintype B] in
theorem part_loss (M : Test I H) (g : A → I) (v : A → ℝ)
    (hv : ∀ x, ((Vᴴ * V) x x).re = 1) :
    ∑ i, ((1 - M.op i) * spectralPart V g v i).trace.re = columnLoss M V g v := by
  simp only [part_success]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_ite_eq,ite_eq_left (Finset.mem_univ _),Matrix.mul_sub,
    Matrix.mul_one,Matrix.sub_mul,Matrix.sub_apply,Complex.sub_re,hv x]

def combinedRows (V : Matrix H A ℂ) (g : A → I) (v : A → ℝ) (U : Matrix H B ℂ)
    (e : B → Edge I) (a b : B → ℝ) (i : I) :=
  spectralPart V g v i + (spectralPart U (fun k => (e k).val.1) a i +
    spectralPart U (fun k => (e k).val.2) b i)

theorem combined_rows_loss (M : Test I H) (g : A → I) (v : A → ℝ)
    (e : B → Edge I) (a b : B → ℝ)
    (hv : ∀ x, ((Vᴴ * V) x x).re = 1) (hu : ∀ k, ((Uᴴ * U) k k).re = 1) :
    ∑ i, ((1-M.op i) * combinedRows V g v U e a b i).trace.re =
      combinedLoss M V g v U e a b := by
  simp only [combinedRows,Matrix.mul_add,trace_add,Complex.add_re,Finset.sum_add_distrib]
  rw [part_loss M _ _ hv,part_loss M _ _ hu,part_loss M _ _ hu]
  rfl

end MultipleDecisions
