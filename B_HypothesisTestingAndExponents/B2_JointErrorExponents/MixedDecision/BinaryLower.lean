import InteriorWindow
noncomputable section
namespace MultipleDecisions
open Matrix BlockDiagMemory
open scoped MatrixOrder ComplexOrder
variable {I H : Type} [Fintype I] [Fintype H] [DecidableEq H]

open Real Filter Topology

variable {a b : H → ℝ}

omit [DecidableEq H] in
theorem tilted_window (ha : ∀ x, 0 < a x) (hb : ∀ x, 0 < b x) {s ε d : ℝ}
    (hs : 0 < s) (hs' : s < 1) (he : 0 < ε) (hd : 0 < d) (n : ℕ) :
    moment a b s ^ n ≤ exp (ε*n) * (∑ x, min (prodLaw a n x) (prodLaw b n x)) +
      (exp (-d*ε) * moment a b (s+d)) ^ n + (exp (-d*ε) * moment a b (s-d)) ^ n := by
  have h : exp (-d*ε) ^ n = exp (-d*(ε*n)) := by
    rw [← exp_nat_mul]; congr 1; ring
  rw [← power_moment ha hb,mul_pow,mul_pow,h,← power_moment ha hb,← power_moment ha hb,
    Finset.mul_sum,Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun x _ => point_window
    (Finset.prod_pos (fun i _ => ha (x i))) (Finset.prod_pos (fun i _ => hb (x i)))
    hs hs' hd (by positivity)

omit [DecidableEq H] in
theorem binary_lower (ha : ∀ x, 0 < a x) (hb : ∀ x, 0 < b x)
    {s ε C : ℝ} (hs : 0 < s) (hs' : s < 1) (he : 0 < ε)
    (hm : ∀ t ∈ Set.Icc (0:ℝ) 1, moment a b s ≤ moment a b t)
    (hc : exp (-C) ≤ moment a b s) :
    ∀ᶠ n : ℕ in atTop, exp (-(C+ε)*n) / 2 ≤
      ∑ x, min (prodLaw a n x) (prodLaw b n x) := by
  obtain ⟨d,hd,l,r⟩ := strict_shifts ha hb hs hs' he hm ((exp_pos _).trans_le hc)
  have nn (t) : 0 ≤ exp (-d*ε) * moment a b t :=
    mul_nonneg (exp_pos _).le (Finset.sum_nonneg fun x _ => (mean_pos (ha x) (hb x) t).le)
  filter_upwards [powers_small (nn _) l, powers_small (nn _) r] with n hl hr
  have e := tilted_window ha hb hs hs' he hd n
  have h := pow_le_pow_left₀ (exp_pos _).le hc n
  apply le_of_mul_le_mul_left _ (exp_pos (ε * n))
  rw [← mul_div_assoc,← exp_add,show ε * n + -(C+ε) * n = (n:ℝ)*(-C) by ring,exp_nat_mul]
  linarith

variable [LinearOrder I] {p : I → H → ℝ}

omit [Fintype I] [DecidableEq H] in
theorem oriented {C : ℝ} (hc : leastChernoff p C) :
    ∃ e : Edge I, ∀ t ∈ Set.Icc (0:ℝ) 1, exp (-C) ≤ moment (p e.val.1) (p e.val.2) t := by
  obtain ⟨i,j,d,h⟩ := hc.2
  rcases lt_or_gt_of_ne d with q|q
  · exact ⟨⟨(i,j),q⟩,h⟩
  refine ⟨⟨(j,i),q⟩,fun t ht => ?_⟩
  refine (h (1-t) ⟨sub_nonneg.mpr ht.2,sub_le_self _ ht.1⟩).trans_eq ?_
  exact Finset.sum_congr rfl fun x _ => by simp [tilt,mul_comm]

theorem pair_sum_lower (hp : ∀ i x, 0 < p i x) (ht : ∀ i, ∑ x, p i x = 1)
    (hd : Function.Injective p) {C ε : ℝ} (hc : leastChernoff p C) (he : 0 < ε)
    {w : I → ℝ} (hw : ∀ i, 0 < w i) :
    ∃ m > 0, ∀ᶠ n : ℕ in atTop, m * exp (-(C+ε)*n) ≤ pairSum (copies (states p) n) w := by
  obtain ⟨e,h⟩ := oriented hc
  let i := e.val.1
  let j := e.val.2
  obtain ⟨s,hs,hs',_,g⟩ := interior_minimum (hp i) (hp j) (ht i) (ht j) (hd.ne e.property.ne)
  let m := min (w i) (w j)
  have hm : 0 < m := lt_min (hw i) (hw j)
  refine ⟨m/2,by positivity,?_⟩
  filter_upwards [binary_lower (hp i) (hp j) hs hs' he g (h s ⟨hs.le,hs'.le⟩)] with n hn
  have hv := words_table (p := p) ⟨fun a x => (hp a x).le,ht⟩ n
  rw [words_eq,pairSum]
  simp_rw [diagonal_edge hv (fun a => (hw a).le)]
  have hnn (i x) := mul_nonneg (hw i).le (hv.1 i x)
  refine le_trans ?_ (Finset.single_le_sum (fun d _ => Finset.sum_nonneg fun x _ =>
    le_min (hnn _ _) (hnn _ _)) (Finset.mem_univ e))
  rw [div_mul_eq_mul_div,mul_div_assoc]
  refine (mul_le_mul_of_nonneg_left hn hm.le).trans ?_
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun x _ => le_min
    (mul_le_mul (min_le_left _ _) (min_le_left _ _) (le_min (hv.1 i x) (hv.1 j x)) (hw i).le)
    (mul_le_mul (min_le_right _ _) (min_le_right _ _) (le_min (hv.1 i x) (hv.1 j x)) (hw j).le)

end MultipleDecisions
