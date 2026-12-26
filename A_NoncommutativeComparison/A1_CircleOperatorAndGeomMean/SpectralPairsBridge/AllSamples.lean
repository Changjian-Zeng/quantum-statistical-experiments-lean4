import ClusterBranch
noncomputable section
namespace SpectralPairs
open Filter Topology Matrix
open scoped MatrixOrder ComplexOrder

theorem branch_all {q : ℝ} (hq : 0 < q) (hl : q < 1) {x : ℕ → ℝ} (h : Branch q x) :
    ∃ f : ℝ → ℝ, AnalyticAt ℝ f 0 ∧ 0 < f 0 ∧ ∀ j : ℕ, f (q^j) = x j := by
  classical
  obtain ⟨f,hf,p,e⟩ := h
  let g := fun t => if u : ∃ j : ℕ, q^j = t then x u.choose else f t
  obtain ⟨N,H⟩ := eventually_atTop.mp e
  have localEq : f =ᶠ[𝓝 0] g := by
    filter_upwards [gt_mem_nhds (pow_pos hq N)] with t ht
    unfold g
    split
    · rename_i u
      rw [← u.choose_spec] at ht
      apply (congrArg f u.choose_spec.symm).trans
      exact H _ (le_of_lt ((pow_right_strictAnti₀ hq hl).lt_iff_gt.mp ht))
    · rfl
  refine ⟨g,hf.congr localEq,localEq.eq_of_nhds ▸ p,?_⟩
  intro j
  have u : ∃ k : ℕ, q^k = q^j := ⟨j,rfl⟩
  rw [show g (q^j) = x u.choose by simp [g,u],
    (pow_right_strictAnti₀ hq hl).injective u.choose_spec]

theorem full_moment {m n : ℕ} {A B : Mat m} {X : Mat n} {b : Fin n → ℝ}
    (p : Support A B X b) {q : ℝ} (hq : 0 < q) (hl : q < 1)
    (h : ∀ i, Branch q (fun j => atoms p j i)) : MomentGerm p := by
  choose f ha hp hv using fun i => branch_all hq hl (h i)
  let F : (Option Unit → ℝ) → ℝ := fun z =>
    ∑ i, b i * Real.exp (z none * Real.log (f i (z (some ()))))
  refine ⟨q,hq,hl,F,?_,?_⟩
  · have t (i : Option Unit) : AnalyticAt ℝ (fun z : Option Unit → ℝ => z i) 0 :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Option Unit => ℝ) i).analyticAt 0
    apply Finset.analyticAt_fun_sum
    intro i _
    have u := ((analyticAt_log (hp i)).comp (ha i)).comp
      (f := fun z : Option Unit → ℝ => z (some ())) (t (some ()))
    exact analyticAt_const.mul ((t none).mul u).rexp
  · intro j u
    unfold F moment
    exact Finset.sum_congr rfl fun i _ => by simp [hv]

end SpectralPairs