import QuantumCommon.TriangleHinge

/-! Finite upper envelopes of linear forms on the nonnegative quadrant. -/
namespace QuantumCommon

variable {I : Type}

private theorem triangle_cut [DecidableEq I] (a b : I → ℝ) (S : Finset I)
    (hS : S.Nonempty) (hn : ∀ i ∈ S, (S.erase i).Nonempty) :
    ∃ (i : I) (hi : i ∈ S) (c u : ℝ), 0 ≤ c ∧ 0 ≤ u ∧ ∀ x y : ℝ, 0 ≤ x → 0 ≤ y →
      S.sup' hS (fun k => a k*x + b k*y) =
        (S.erase i).sup' (hn i hi) (fun k => a k*x + b k*y) + c * (x - min x (u*y)) := by
  by_cases hw : ∀ i ∈ S, ∃ x y : ℝ, 0 ≤ x ∧ 0 ≤ y ∧
      ∀ k ∈ S, k ≠ i → a k*x + b k*y < a i*x + b i*y
  · obtain ⟨i,hi,hai⟩ := Finset.exists_max_image S a hS
    obtain ⟨j,hj,haj⟩ := Finset.exists_max_image (S.erase i) a (hn i hi)
    obtain ⟨x,y,hx,hy,h⟩ := hw i hi
    obtain ⟨hne,hs⟩ := Finset.mem_erase.mp hj
    exact ⟨i,hi,triangle_hinge a b hS hi (hn i hi) hj hai haj ⟨x,y,hx,hy,h j hs hne⟩ (hw j hs)⟩
  push Not at hw
  obtain ⟨i,hi,hw⟩ := hw
  refine ⟨i,hi,0,0,le_rfl,le_rfl,?_⟩
  intro x y hx hy
  obtain ⟨j,hj,hne,hij⟩ := hw x y hx hy
  let f := fun k => a k*x + b k*y
  rw [zero_mul, add_zero]
  refine le_antisymm (Finset.sup'_le _ _ ?_) (Finset.sup'_le _ _ ?_)
  · intro k hk
    by_cases he : k = i
    · subst k
      exact hij.trans (Finset.le_sup' f (Finset.mem_erase.mpr ⟨hne,hj⟩))
    · exact Finset.le_sup' f (Finset.mem_erase.mpr ⟨he,hk⟩)
  · exact fun k hk => Finset.le_sup' f (Finset.mem_of_mem_erase hk)

private theorem triangle_finite [DecidableEq I] (a b : I → ℝ) (S : Finset I)
    (hS : S.Nonempty) :
    ∃ A B : ℝ, ∃ n : ℕ, ∃ c u : Fin n → ℝ,
      (∀ k, 0 ≤ c k) ∧ (∀ k, 0 ≤ u k) ∧ ∀ x y : ℝ, 0 ≤ x → 0 ≤ y →
        S.sup' hS (fun i => a i * x + b i * y) =
          A * x + B * y - ∑ k, c k * min x (u k * y) := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases hn : ∀ i ∈ S, (S.erase i).Nonempty
    · obtain ⟨i,hi,r,t,hr,ht,he⟩ := triangle_cut a b S hS hn
      obtain ⟨A,B,n,c,u,hc,hu,h⟩ := ih (S.erase i) (Finset.erase_ssubset hi) (hn i hi)
      refine ⟨A+r,B,n+1,Fin.cons (α := fun _ => ℝ) r c,Fin.cons (α := fun _ => ℝ) t u,?_,?_,?_⟩
      · intro k
        cases k using Fin.cases with
        | zero => exact hr
        | succ j => simpa using hc j
      · intro k
        cases k using Fin.cases with
        | zero => exact ht
        | succ j => simpa using hu j
      intro x y hx hy
      rw [he x y hx hy, h x y hx hy, Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ]
      ring
    push Not at hn
    obtain ⟨i,hi,he⟩ := hn
    have hs : S = {i} := by
      have h0 : S.erase i = ∅ := he
      calc
        S = insert i (S.erase i) := (Finset.insert_erase hi).symm
        _ = {i} := by simp [h0]
    subst S
    refine ⟨a i,b i,0,0,0,fun k => Fin.elim0 k,fun k => Fin.elim0 k,?_⟩
    intro x y _ _
    simp

/-- A finite upper envelope is linear minus a nonnegative sum of elementary minima.
The coefficients of the original forms need not be nonnegative. -/
theorem triangle_envelope [Fintype I] [Nonempty I] (a b : I → ℝ) :
    ∃ A B : ℝ, ∃ n : ℕ, ∃ c u : Fin n → ℝ,
      (∀ k, 0 ≤ c k) ∧ (∀ k, 0 ≤ u k) ∧ ∀ x y : ℝ, 0 ≤ x → 0 ≤ y →
        Finset.univ.sup' Finset.univ_nonempty (fun i => a i * x + b i * y) =
          A * x + B * y - ∑ k, c k * min x (u k * y) := by
  classical
  exact triangle_finite a b Finset.univ Finset.univ_nonempty

end QuantumCommon
