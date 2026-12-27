import NcCostDef

namespace NoncommutingTargetRates

open Finset Matrix

variable {m : ℕ} {D I O P : Type}
    [DecidableEq D] [DecidableEq I] [DecidableEq O] [DecidableEq P]

def basisAtom (x : OpIndex m D O) (y : OpIndex m D I) : Atom m D I O :=
  (fun i => .inr (x.1 i,y.1 i),x.2,y.2)

theorem letter_grid (x y u v : Fin m → D × D) :
    (∏ i, Matrix.single (x i) (y i) (1:ℂ) (u i) (v i)) =
      if x = u ∧ y = v then 1 else 0 := by
  by_cases h : x = u ∧ y = v
  · simp [h.1,h.2]
  rw [ite_eq_right h]
  have he : ∃ i, ¬(x i = u i ∧ y i = v i) := by
    by_contra! hh
    exact h ⟨funext fun i => (hh i).1,funext fun i => (hh i).2⟩
  obtain ⟨i,hi⟩ := he
  exact prod_eq_zero (mem_univ i) (by simp [hi])

theorem basis_atom_eq (x : OpIndex m D O) (y : OpIndex m D I) :
    AtomMat (basisAtom x y) = Matrix.single x y (1:ℂ) := by
  ext u v
  change Matrix.single x.2 y.2 (1:ℂ) u.2 v.2 *
    (∏ i, Matrix.single (x.1 i) (y.1 i) (1:ℂ) (u.1 i) (v.1 i)) = _
  rw [letter_grid, Matrix.single_apply, Matrix.single_apply]
  rcases x with ⟨x,a⟩
  rcases y with ⟨y,b⟩
  rcases u with ⟨u,c⟩
  rcases v with ⟨v,d⟩
  simp only [Prod.mk.injEq]
  split_ifs <;> simp <;> tauto

variable [Fintype D] [Fintype I] [Fintype O]

theorem basis_atom_sum (A : Super m D I O) :
    (∑ x : OpIndex m D O × OpIndex m D I, A x.1 x.2 • AtomMat (basisAtom x.1 x.2)) = A := by
  rw [Fintype.sum_prod_type]
  refine Eq.trans ?_ (Matrix.matrix_eq_sum_single A).symm
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  rw [basis_atom_eq]
  ext i j
  simp [Matrix.single_apply]

theorem decomp_exists (M : ℝ) (A : Super m D I O) :
    {r | Decomp M A r}.Nonempty := by
  let a (x : OpIndex m D O × OpIndex m D I) := basisAtom x.1 x.2
  let c (x : OpIndex m D O × OpIndex m D I) := A x.1 x.2
  exact ⟨_,_,inferInstance,c,a,basis_atom_sum A,rfl⟩

theorem nu_nonneg {M : ℝ} (h : 1 ≤ M) (A : Super m D I O) :
    0 ≤ Nu M A :=
  le_csInf (decomp_exists M A) fun _ hr => decomp_nonneg h hr

theorem le_nu {M r : ℝ} {A : Super m D I O}
    (h : ∀ s, Decomp M A s → r ≤ s) : r ≤ Nu M A :=
  le_csInf (decomp_exists M A) h

end NoncommutingTargetRates
