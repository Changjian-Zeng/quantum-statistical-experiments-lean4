import ProductOverlap
noncomputable section
namespace MultipleDecisions
open Matrix BlockDiagMemory
open scoped MatrixOrder ComplexOrder
variable {I H : Type} [Fintype I] [Fintype H] [DecidableEq H]

open Real Filter Topology

def tilt (a b : H → ℝ) (s : ℝ) (x : H) := a x ^ s * b x ^ (1-s)

theorem weights_apart {a b c u v t : ℝ}
    (hu : 0 < u) (hu' : u < 1) (hv : 0 < v) (hv' : v < 1) (ht : 0 < t) (ht' : t < 1)
    (e : u*a+(1-u)*b = v*b+(1-v)*c)
    (f : u*a+(1-u)*b = t*c+(1-t)*a) : a = b := by
  rcases lt_trichotomy a b with h | h | h
  · rcases le_total a c with k|k
    · by_cases j : c ≤ b
      · nlinarith [mul_pos (sub_pos.mpr ht') (sub_pos.mpr h),
          mul_nonneg hv.le (sub_nonneg.mpr j),mul_nonneg (sub_nonneg.mpr ht'.le) (sub_nonneg.mpr k)]
      nlinarith [mul_pos hu (sub_pos.mpr h),
        mul_nonneg (sub_nonneg.mpr hv'.le) (sub_nonneg.mpr (le_of_not_ge j))]
    nlinarith [mul_pos (sub_pos.mpr hu') (sub_pos.mpr h),mul_nonneg ht.le (sub_nonneg.mpr k)]
  · exact h
  · by_cases j : b ≤ c
    · by_cases k : c ≤ a
      · nlinarith [mul_pos (sub_pos.mpr ht') (sub_pos.mpr h),
          mul_nonneg hv.le (sub_nonneg.mpr j),mul_nonneg (sub_nonneg.mpr ht'.le) (sub_nonneg.mpr k)]
      nlinarith [mul_pos (sub_pos.mpr hu') (sub_pos.mpr h),
        mul_nonneg ht.le (sub_nonneg.mpr (le_of_not_ge k))]
    nlinarith [mul_pos hu (sub_pos.mpr h),
      mul_nonneg (sub_nonneg.mpr hv'.le) (sub_nonneg.mpr (le_of_not_ge j))]

omit [DecidableEq H] in
theorem strict_mix {A B : H → ℝ} {q : ℝ} (a : ∀ x, 0 < A x) (b : ∀ x, 0 < B x)
    (d : A ≠ B) (u : ∑ x, A x ≤ q) (v : ∑ x, B x ≤ q) :
    ∑ x, √(A x * B x) < q := by
  have ne : ∃ x, A x ≠ B x := Function.ne_iff.mp d
  obtain ⟨x,h⟩ := ne
  have p (y) := div_pos (add_pos (a y) (b y)) (show (0:ℝ) < 2 by norm_num)
  calc
    _ < ∑ y, (A y + B y)/2 := by
      refine Finset.sum_lt_sum (fun y _ => (Real.sqrt_le_left (p y).le).mpr
        (by nlinarith [sq_nonneg (A y - B y)])) ⟨x,Finset.mem_univ _,?_⟩
      exact (Real.sqrt_lt' (p x)).mpr (by nlinarith [sq_pos_of_ne_zero (sub_ne_zero.mpr h)])
    _ ≤ _ := by rw [← Finset.sum_div, Finset.sum_add_distrib]; linarith

theorem mix_eq {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (u v t i j k : ℝ) :
    √(geometric a b c u v t * geometric a b c i j k) =
    geometric a b c ((u+i)/2) ((v+j)/2) ((t+k)/2) := by
  have p {x : ℝ} (hx : 0 < x) (r s : ℝ) :
      x ^ ((r+s)/2) = √(x^r * x^s) := by
    rw [← Real.rpow_add hx, Real.sqrt_eq_rpow,← Real.rpow_mul hx.le,div_eq_mul_one_div]
  unfold geometric
  rw [p ha,p hb,p hc]
  rw [show a^u*b^v*c^t*(a^i*b^j*c^k) = (a^u*a^i)*(b^v*b^j)*(c^t*c^k) by ring]
  rw [Real.sqrt_mul (by positivity),Real.sqrt_mul (by positivity)]

def pairTilt (p : I → H → ℝ) (C : ℝ) :=
  ∀ i j, i ≠ j → ∃ s : ℝ, 0 < s ∧ s < 1 ∧ ∑ x, tilt (p i) (p j) s x ≤ exp (-C)

omit [Fintype I] [DecidableEq H] in
theorem tilted_gap {p : I → H → ℝ} {C : ℝ} (hp : ∀ i x, 0 < p i x)
    (hd : Function.Injective p) (h : pairTilt p C)
    {i j k : I} (a : i ≠ j) (b : j ≠ k) (c : k ≠ i) :
    ∃ u v t : ℝ, 0 ≤ u ∧ 0 ≤ v ∧ 0 ≤ t ∧ u+v+t = 1 ∧
      ∑ x, geometric (p i x) (p j x) (p k x) u v t < exp (-C) := by
  obtain ⟨u,hu,hu',s⟩ := h i j a
  obtain ⟨v,hv,hv',r⟩ := h j k b
  obtain ⟨t,ht,ht',z⟩ := h k i c
  have pos (i j : I) (u : ℝ) x : 0 < tilt (p i) (p j) u x :=
    mul_pos (rpow_pos_of_pos (hp _ _) _) (rpow_pos_of_pos (hp _ _) _)
  by_cases e : tilt (p i) (p j) u = tilt (p j) (p k) v
  · have f : tilt (p i) (p j) u ≠ tilt (p k) (p i) t := by
      intro eq
      apply a
      apply hd
      funext x
      have l := congrArg Real.log (congrFun e x)
      have m := congrArg Real.log (congrFun eq x)
      simp only [tilt,Real.log_mul (rpow_pos_of_pos (hp _ _) _).ne'
        (rpow_pos_of_pos (hp _ _) _).ne', Real.log_rpow (hp _ _)] at l m
      exact Real.log_injOn_pos (hp i x) (hp j x) (weights_apart hu hu' hv hv' ht ht' l m)
    refine ⟨(u+(1-t))/2,((1-u)+0)/2,(0+t)/2,by linarith,by linarith,by linarith,
      by ring,?_⟩
    refine lt_of_eq_of_lt ?_ (strict_mix (pos i j u) (pos k i t) f s z)
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← mix_eq (hp _ _) (hp _ _) (hp _ _)]
    simp [geometric,tilt,mul_comm]
  refine ⟨(u+0)/2,((1-u)+v)/2,(0+(1-v))/2,by linarith,by linarith,by linarith,
    by ring,?_⟩
  refine lt_of_eq_of_lt ?_ (strict_mix (pos i j u) (pos j k v) e s r)
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← mix_eq (hp _ _) (hp _ _) (hp _ _)]
  simp [geometric,tilt]

section
variable [LinearOrder I] {p : I → H → ℝ} {C : ℝ}

omit [DecidableEq H] in
theorem strict_exponent (hp : ∀ i x, 0 < p i x) (hd : Function.Injective p)
    (h : pairTilt p C) : ∃ r > C, overlapGap p r := by
  have z : ∀ᶠ r in 𝓝 C, overlapGap p r := by
    unfold overlapGap
    rw [eventually_all]
    intro e
    rw [eventually_all]
    intro k
    by_cases a : k = e.val.1
    · exact Eventually.of_forall (fun _ n => False.elim (n a))
    by_cases b : k = e.val.2
    · exact Eventually.of_forall (fun _ _ n => False.elim (n b))
    obtain ⟨u,v,t,g,j,l,m,f⟩ := tilted_gap hp hd h e.property.ne (Ne.symm b) a
    have hc : ContinuousAt (fun r => Real.exp (-r)) C := by fun_prop
    filter_upwards [continuousAt_const.eventually_lt hc f] with r hr
    exact fun _ _ => ⟨u,v,t,g,j,l,m,hr.le⟩
  exact ((show ∀ᶠ r in 𝓝[>] C, C < r from self_mem_nhdsWithin).and
    (z.filter_mono nhdsWithin_le_nhds)).exists

theorem uniform_diagonal_rate [Nonempty I] (hp : ∀ i x, 0 < p i x)
    (ht : ∀ i, ∑ x, p i x = 1) (hd : Function.Injective p) (h : pairTilt p C) :
    ∃ r > C, ∀ n : ℕ, additive (copies (states p) n) (count I * exp (-r*n)) := by
  obtain ⟨r,hr,gap⟩ := strict_exponent hp hd h
  exact ⟨r,hr,power_additive ⟨fun i x => (hp i x).le,ht⟩ hp gap⟩

end
end MultipleDecisions
