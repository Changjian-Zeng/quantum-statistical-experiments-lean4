import InteriorExponent
noncomputable section
namespace MultipleDecisions
open Matrix BlockDiagMemory
open scoped MatrixOrder ComplexOrder
variable {I H : Type} [Fintype I] [Fintype H] [DecidableEq H]

open Real Filter Topology

def leastChernoff (p : I → H → ℝ) (C : ℝ) :=
  pairTilt p C ∧ ∃ i j, i ≠ j ∧ ∀ s ∈ Set.Icc (0 : ℝ) 1,
    exp (-C) ≤ ∑ x, tilt (p i) (p j) s x

omit [DecidableEq H] in
theorem interior_minimum {a b : H → ℝ} (ha : ∀ x, 0 < a x) (hb : ∀ x, 0 < b x)
    (ua : ∑ x, a x = 1) (ub : ∑ x, b x = 1) (d : a ≠ b) :
    ∃ s : ℝ, 0 < s ∧ s < 1 ∧ (∑ x, tilt a b s x) < 1 ∧
      ∀ t ∈ Set.Icc (0 : ℝ) 1, ∑ x, tilt a b s x ≤ ∑ x, tilt a b t x := by
  have hm : ∑ x, tilt a b (1/2) x < 1 := by
    refine lt_of_eq_of_lt ?_ (strict_mix ha hb d ua.le ub.le)
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [tilt,show (1:ℝ)-1/2 = 1/2 by norm_num,Real.sqrt_mul (ha _).le,
      Real.sqrt_eq_rpow,Real.sqrt_eq_rpow]
  have h : Continuous (fun t => ∑ x, tilt a b t x) := by
    refine continuous_finsetSum _ fun x _ => ?_
    exact (continuous_const.rpow continuous_id (fun _ => .inl (ha x).ne')).mul
      (continuous_const.rpow (continuous_const.sub continuous_id) (fun _ => .inl (hb x).ne'))
  obtain ⟨s,hs,u⟩ := isCompact_Icc.exists_isMinOn
    (Set.nonempty_Icc.mpr (show (0:ℝ) ≤ 1 by norm_num)) h.continuousOn
  have lt := lt_of_le_of_lt (u (show 1/2 ∈ Set.Icc (0:ℝ) 1 by norm_num)) hm
  refine ⟨s,lt_of_le_of_ne hs.1 ?_,lt_of_le_of_ne hs.2 ?_,lt,fun _ ht => u ht⟩
  · intro e
    subst s
    simp [tilt,ub] at lt
  intro e
  subst s
  simp [tilt,ua] at lt

omit [DecidableEq H] in
theorem least_exists [Nontrivial I] {p : I → H → ℝ}
    (hp : ∀ i x, 0 < p i x) (ht : ∀ i, ∑ x, p i x = 1) (hd : Function.Injective p) :
    ∃ C > 0, leastChernoff p C := by
  classical
  obtain ⟨i,j,d⟩ := exists_pair_ne I
  have : Nonempty H := by
    by_contra! h
    have := ht i
    simp at this
  let J := {x : I × I // x.1 ≠ x.2}
  have : Nonempty J := ⟨⟨(i,j),d⟩⟩
  have a (z : J) := interior_minimum (hp z.val.1) (hp z.val.2)
    (ht z.val.1) (ht z.val.2) (hd.ne z.property)
  choose s l r u v using a
  let q := fun z : J => ∑ x, tilt (p z.val.1) (p z.val.2) (s z) x
  obtain ⟨z,_,hz⟩ := Finset.exists_max_image Finset.univ q Finset.univ_nonempty
  have hq : 0 < q z := Finset.sum_pos (fun x _ => mul_pos (rpow_pos_of_pos (hp _ _) _)
    (rpow_pos_of_pos (hp _ _) _)) Finset.univ_nonempty
  refine ⟨-log (q z),neg_pos.mpr (log_neg hq (u z)),?_,z.val.1,z.val.2,z.property,?_⟩
  · intro x y he
    let t : J := ⟨(x,y),he⟩
    refine ⟨s t,l t,r t,?_⟩
    rw [neg_neg,exp_log hq]
    exact hz t (Finset.mem_univ _)
  rw [neg_neg,exp_log hq]
  exact v z

theorem classical_exponent [LinearOrder I] [Nontrivial I] {p : I → H → ℝ}
    (hp : ∀ i x, 0 < p i x) (ht : ∀ i, ∑ x, p i x = 1) (hd : Function.Injective p) :
    ∃ C > 0, leastChernoff p C ∧ ∃ r > C, ∀ n : ℕ,
      additive (copies (states p) n) (count I * exp (-r*n)) := by
  obtain ⟨C,hc,g⟩ := least_exists hp ht hd
  exact ⟨C,hc,g,uniform_diagonal_rate hp ht hd g.1⟩

end MultipleDecisions
