import TripleOverlap
noncomputable section
namespace MultipleDecisions
open Matrix BlockDiagMemory
open scoped MatrixOrder ComplexOrder
variable {I H : Type} [Fintype I] [Fintype H] [DecidableEq H]

open Real Filter
variable [LinearOrder I] {p : I → H → ℝ}

def words (p : I → H → ℝ) (n : ℕ) (i : I) (x : Fin n → H) := ∏ t, p i (x t)

omit [Fintype I] [LinearOrder I] [DecidableEq H] in
theorem words_table (hp : table p) (n : ℕ) : table (words p n) := by
  refine ⟨fun i x => Finset.prod_nonneg fun j _ => hp.1 i _,fun i => ?_⟩
  unfold words
  rw [← Fintype.sum_pow,hp.2,one_pow]

omit [Fintype I] [LinearOrder I] [Fintype H] in
theorem words_eq (p : I → H → ℝ) (n : ℕ) : copies (states p) n = states (words p n) := by
  funext i
  ext x y
  rw [copies,tensorPowerMat_apply,states,states,diagonal_apply]
  by_cases h : x = y
  · subst y
    simp [words]
  obtain ⟨a,ha⟩ := Function.ne_iff.mp h
  rw [ite_eq_right h]
  apply Finset.prod_eq_zero (Finset.mem_univ a)
  exact diagonal_apply_ne _ ha

def geometric (a b c u v t : ℝ) := a^u * b^v * c^t

theorem min_geometric {a b c u v t : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (ht : 0 ≤ t) (hs : u+v+t = 1) :
    min (min a b) c ≤ geometric a b c u v t := by
  let m := min (min a b) c
  have hm : 0 < m := lt_min (lt_min ha hb) hc
  have ma : m ≤ a := (min_le_left _ _).trans (min_le_left _ _)
  have mb : m ≤ b := (min_le_left _ _).trans (min_le_right _ _)
  calc
    _ = m^u * m^v * m^t := by rw [← Real.rpow_add hm,← Real.rpow_add hm,hs,Real.rpow_one]
    _ ≤ _ := mul_le_mul (mul_le_mul (Real.rpow_le_rpow hm.le ma hu) (Real.rpow_le_rpow hm.le mb hv)
      (by positivity) (by positivity)) (Real.rpow_le_rpow hm.le (min_le_right _ _) ht)
      (by positivity) (by positivity)

def overlapGap (p : I → H → ℝ) (r : ℝ) :=
  ∀ (e : Edge I) (k : I), k ≠ e.val.1 → k ≠ e.val.2 →
    ∃ u v t : ℝ, 0 ≤ u ∧ 0 ≤ v ∧ 0 ≤ t ∧ u+v+t = 1 ∧
      ∑ x, geometric (p e.val.1 x) (p e.val.2 x) (p k x) u v t ≤ exp (-r)

omit [DecidableEq H] [Fintype I] in
theorem triple_power (hp : ∀ i x, 0 < p i x) {r : ℝ} (gap : overlapGap p r)
    (n : ℕ) (e : Edge I) (k : I) :
    ∑ x : Fin n → H, commonPart (fun i => words p n i x) e k ≤ exp (-r*n) := by
  by_cases h : k = e.val.1 ∨ k = e.val.2
  · simp [commonPart,h,(exp_pos _).le]
  obtain ⟨u,v,t,hu,hv,ht,hs,hg⟩ := gap e k (fun a => h (.inl a)) (fun a => h (.inr a))
  let f := fun x => geometric (p e.val.1 x) (p e.val.2 x) (p k x) u v t
  have pos (i x) : 0 < words p n i x := Finset.prod_pos (fun j _ => hp i _)
  have pow (i) (x : Fin n → H) (z : ℝ) :
      words p n i x ^ z = ∏ j, p i (x j) ^ z := by
    unfold words
    exact (Real.finsetProd_rpow _ _ (fun j _ => (hp i (x j)).le) _).symm
  calc
    _ ≤ (∑ x, f x)^n := by
      rw [Fintype.sum_pow]
      refine Finset.sum_le_sum fun x _ => ?_
      rw [commonPart,ite_eq_right h]
      refine (min_geometric (pos _ x) (pos _ x) (pos _ x) hu hv ht hs).trans_eq ?_
      simp only [geometric,pow,f,Finset.prod_mul_distrib]
    _ ≤ (exp (-r))^n := pow_le_pow_left₀ (Finset.sum_nonneg fun x _ => by
      unfold geometric
      have a := hp e.val.1 x
      have b := hp e.val.2 x
      have c := hp k x
      positivity) hg n
    _ = _ := by rw [← Real.exp_nat_mul,mul_comm]

def count (I : Type) [LinearOrder I] [Fintype I] : ℝ :=
  Fintype.card (Edge I) * (Fintype.card I : ℝ)

theorem power_additive [Nonempty I] (hp : table p) (h : ∀ i x, 0 < p i x)
    {r : ℝ} (gap : overlapGap p r) (n : ℕ) :
    additive (copies (states p) n) (count I * exp (-r*n)) := by
  rw [words_eq]
  intro w hw
  refine (diagonal_uniform (words_table hp n) w hw).trans ?_
  unfold triple
  rw [Finset.sum_comm]
  calc
    _ ≤ ∑ _e : Edge I, ∑ _k : I, exp (-r*n) := by
      refine Finset.sum_le_sum fun e _ => ?_
      rw [Finset.sum_comm]
      exact Finset.sum_le_sum fun k _ => triple_power h gap n e k
    _ = _ := by simp [count,mul_assoc]

end MultipleDecisions
