import PowerMajorization.Core
noncomputable section
namespace PowerMajorization
open Real AddMonoidAlgebra
variable {μ ν : Atoms} {ι : Type} [Fintype ι]

theorem avg_add (μ ν : Atoms) (f : ℝ → ℝ) : avg (μ+ν) f = avg μ f + avg ν f := by
  unfold avg
  rw [coeff_add]
  exact Finsupp.sum_add_index' (h := fun u r => r * f u) (fun _ => zero_mul _)
    (fun _ _ _ => add_mul _ _ _)

@[simp] theorem avg_zero (f : ℝ → ℝ) : avg 0 f = 0 := by simp [avg]

@[simp] theorem avg_single (u r : ℝ) (f : ℝ → ℝ) : avg (single u r) f = r * f u :=
  Finsupp.sum_single_index (h := fun x c => c * f x) (zero_mul _)

@[simp] theorem avg_one (f : ℝ → ℝ) : avg 1 f = f 0 :=
  (avg_single 0 1 f).trans (one_mul _)

theorem avg_sum {α : Type} (s : Finset α) (g : α → Atoms) (f : ℝ → ℝ) :
    avg (∑ i ∈ s, g i) f = ∑ i ∈ s, avg (g i) f := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s h ih => rw [Finset.sum_insert h,Finset.sum_insert h,avg_add,ih]

theorem avg_smul (r : ℝ) (μ : Atoms) (f : ℝ → ℝ) : avg (r • μ) f = r * avg μ f := by
  induction μ using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => rw [smul_add,avg_add,hx,hy,avg_add,mul_add]
  | single u c =>
    have eq : r • (single u c : Atoms) = single u (r*c) := by
      ext a
      simp
    rw [eq,avg_single,avg_single,mul_assoc]

theorem avg_sub (μ ν : Atoms) (f : ℝ → ℝ) : avg (μ-ν) f = avg μ f - avg ν f := by
  have h := avg_smul (-1) ν f
  simp only [neg_one_smul,neg_one_mul] at h
  rw [sub_eq_add_neg,avg_add,h,sub_eq_add_neg]

theorem avg_mul (μ ν : Atoms) (f : ℝ → ℝ) :
    avg (μ*ν) f = avg μ (fun u => avg ν (fun v => f (u+v))) := by
  induction μ using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => rw [add_mul,avg_add,hx,hy,avg_add]
  | single u c =>
    rw [avg_single]
    induction ν using AddMonoidAlgebra.induction_linear with
    | zero => simp
    | add x y hx hy => rw [mul_add,avg_add,hx,hy,avg_add,mul_add]
    | single v r => rw [single_mul_single,avg_single,avg_single,mul_assoc]

theorem Positive.mul (hμ : Positive μ) (hν : Positive ν) : Positive (μ*ν) := by
  intro u
  rw [coeff_mul]
  exact Finsupp.sum_nonneg (fun i _ => Finsupp.sum_nonneg fun j _ =>
    ite_nonneg (mul_nonneg (hμ i) (hν j)) le_rfl)

theorem positive_one : Positive 1 := by
  intro u
  change 0 ≤ (single (0:ℝ) (1:ℝ)).coeff u
  simp only [coeff_single,Finsupp.single_apply]
  split <;> norm_num

theorem Positive.pow (hμ : Positive μ) (n : ℕ) : Positive (μ^n) := by
  induction n with
  | zero => rw [pow_zero]; exact positive_one
  | succ n ih => rw [pow_succ]; exact ih.mul hμ

theorem Positive.pos (hμ : Positive μ) {u : ℝ} (hu : u ∈ μ.coeff.support) :
    0 < μ.coeff u := lt_of_le_of_ne (hμ _) (Finsupp.mem_support_iff.mp hu).symm

theorem avg_mono (hμ : Positive μ) {f g : ℝ → ℝ}
    (h : ∀ u ∈ μ.coeff.support, f u ≤ g u) : avg μ f ≤ avg μ g :=
  Finset.sum_le_sum fun u hu => mul_le_mul_of_nonneg_left (h u hu) (hμ u)

theorem moment_pos (hμ : Positive μ) (hne : μ ≠ 0) (s : ℝ) : 0 < moment μ s := by
  apply Finset.sum_pos
  · exact fun i hi => mul_pos (hμ.pos hi) (exp_pos _)
  apply Finsupp.support_nonempty_iff.mpr
  exact fun h => hne (by ext i; simp [h])

theorem moment_mul (μ ν : Atoms) (s : ℝ) : moment (μ*ν) s = moment μ s * moment ν s := by
  unfold moment
  rw [avg_mul]
  simp only [avg,mul_add,exp_add]
  rw [Finset.sum_mul]
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

theorem moment_pow (μ : Atoms) (n : ℕ) (s : ℝ) : moment (μ^n) s = (moment μ s)^n := by
  induction n with
  | zero => simp [moment]
  | succ n ih => rw [pow_succ,moment_mul,ih,pow_succ]

theorem put_overlap (μ : Atoms) (t : ℝ) :
    put μ t = exp t * moment μ 0 - overlap μ t := by
  simp only [put,overlap,moment,avg,zero_mul,exp_zero,mul_one,Finset.mul_sum,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rcases le_total (exp t) (exp i) with h|h
  · rw [min_eq_left h,max_eq_right (sub_nonpos.mpr h)]
    ring
  rw [min_eq_right h,max_eq_left (sub_nonneg.mpr h)]
  ring

theorem law_pos (Y : BinaryClassicalExp ι) : Positive (law Y) := by
  intro u
  rw [law,coeff_sum,Finsupp.finsetSum_apply]
  refine Finset.sum_nonneg fun i _ => ?_
  unfold atom
  split
  · simp only [coeff_single,Finsupp.single_apply]
    split
    · exact Y.p.nonneg i
    exact le_rfl
  simp

theorem avg_law (Y : BinaryClassicalExp ι) (f : ℝ → ℝ) :
    avg (law Y) f = ∑ i, if 0 < Y.p i ∧ 0 < Y.q i then
      Y.p i * f (log (Y.q i / Y.p i)) else 0 := by
  rw [law,avg_sum]
  apply Finset.sum_congr rfl
  intro i _
  unfold atom
  split <;> simp

theorem overlap_law (Y : BinaryClassicalExp ι) (t : ℝ) :
    overlap (law Y) t = ∑ i, min (exp t * Y.p i) (Y.q i) := by
  rw [overlap,avg_law]
  refine Finset.sum_congr rfl fun i _ => ?_
  rcases (Y.p.nonneg i).eq_or_lt with h|h
  · simp [← h, min_eq_left (Y.q.nonneg i)]
  rcases (Y.q.nonneg i).eq_or_lt with k|k
  · simp [← k,min_eq_right (mul_nonneg (exp_pos t).le h.le)]
  rw [ite_eq_left ⟨h,k⟩,exp_log (div_pos k h),mul_min_of_nonneg _ _ h.le,
    mul_div_cancel₀ _ h.ne',mul_comm]

end PowerMajorization