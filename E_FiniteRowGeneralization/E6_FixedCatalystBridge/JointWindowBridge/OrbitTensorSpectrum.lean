import OrbitTensorAction
noncomputable section
namespace LieMemory
open Matrix Module Function

variable {d m : ℕ}

def rowMajorant (X : Space d) : ℝ := ∑ i, ∑ j, ‖X i j‖

theorem tensor_entry (X : Space d) (v : TensorVec d m) (x : TensorWord d m) :
    tensorAction m X v x = ∑ i : Fin m, ∑ j, X (x i) j * v (update x i j) := by
  change (∑ y, tensorMatrix m X x y * v y) = _
  rw [tensor_expand]
  simp only [Matrix.sum_apply,Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => tensor_site_action i X v x

theorem tensor_entry_bound (X : Space d) (v : TensorVec d m) {x : TensorWord d m}
    (greatest : ∀ y, ‖v y‖ ≤ ‖v x‖) :
    ‖tensorAction m X v x‖ ≤ m * rowMajorant X * ‖v x‖ := by
  rw [tensor_entry]
  refine (norm_sum_le _ _).trans ?_
  have site (i : Fin m) : ‖∑ j, X (x i) j * v (update x i j)‖ ≤ rowMajorant X * ‖v x‖ := by
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ (∑ j, ‖X (x i) j‖) * ‖v x‖ := by
        rw [Finset.sum_mul]
        apply Finset.sum_le_sum
        intro j _
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left (greatest _) (norm_nonneg _)
      _ ≤ _ := mul_le_mul_of_nonneg_right (Finset.single_le_sum
        (f := fun i => ∑ j, ‖X i j‖) (fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _)
        (Finset.mem_univ _)) (norm_nonneg _)
  exact (Finset.sum_le_sum (fun i _ => site i)).trans_eq (by simp [mul_assoc])

theorem tensor_eigen_bound {X : Space d} {v : TensorVec d m} {r : ℝ}
    (hv : v ≠ 0) (e : weight (tensorAction m X) v r) : |r| ≤ m * rowMajorant X := by
  have nz : ∃ i, v i ≠ 0 := by
    by_contra! h
    exact hv (PiLp.ext h)
  obtain ⟨i,hi⟩ := nz
  obtain ⟨x,_,h⟩ := Finset.exists_max_image Finset.univ (fun y => ‖v y‖)
    ⟨i,Finset.mem_univ _⟩
  have bound := tensor_entry_bound X v (x := x) (fun y => h y (Finset.mem_univ _))
  unfold weight at e
  rw [e,PiLp.smul_apply,smul_eq_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs] at bound
  exact le_of_mul_le_mul_right bound ((norm_pos_iff.mpr hi).trans_le (h i (Finset.mem_univ _)))

theorem symmetric_max {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] [Nontrivial E] {Z : End ℂ E}
    (sym : Z.IsSymmetric) {R : ℝ}
    (bd : ∀ x : E, x ≠ 0 → ∀ r : ℝ, weight Z x r → |r| ≤ R) :
    ∃ hi : ℝ, spectralBounds Z (-R) hi ∧ hi ≤ R ∧ Z.HasEigenvalue (hi : ℂ) := by
  let n := finrank ℂ E
  let hn : finrank ℂ E = n := rfl
  let i : Fin n := ⟨0,finrank_pos⟩
  let hi := sym.eigenvalues hn i
  have top : Z.HasEigenvalue (hi : ℂ) := sym.hasEigenvalue_eigenvalues hn i
  obtain ⟨v,hv⟩ := top.exists_hasEigenvector
  refine ⟨hi,?_,(abs_le.mp (bd v hv.2 hi hv.apply_eq_smul)).2,top⟩
  intro x hx r h
  refine ⟨(abs_le.mp (bd x hx r h)).1,?_⟩
  have eig : Z.HasEigenvalue (r : ℂ) :=
    Module.End.hasEigenvalue_of_hasEigenvector ⟨Module.End.mem_eigenspace_iff.mpr h,hx⟩
  obtain ⟨j,hj⟩ := sym.exists_eigenvalues_eq hn eig
  have eq : sym.eigenvalues hn j = r := Complex.ofReal_injective hj
  rw [← eq]
  exact sym.eigenvalues_antitone hn (show i ≤ j from Nat.zero_le _)

theorem tensor_symmetric {X : Space d} (hh : X.IsHermitian) (m : ℕ) :
    (tensorAction m X).IsSymmetric := by
  intro x y
  have e := LinearMap.adjoint_inner_left (tensorAction m X) y x
  rw [← tensor_adjoint,hh.eq] at e
  exact e

theorem restricted_spectrum {X : Space d} (hx : X.IsHermitian)
    {P : Submodule ℂ (TensorVec d m)} (hp : P ≠ ⊥)
    (keep : ∀ x ∈ P, tensorAction m X x ∈ P) :
    ∃ lo hi : ℝ, spectralBounds ((tensorAction m X).restrict keep) lo hi ∧
      hi - lo ≤ m * (2 * rowMajorant X) ∧
      Module.End.HasEigenvalue ((tensorAction m X).restrict keep) (hi : ℂ) := by
  let _ : Nontrivial P := Submodule.nontrivial_iff_ne_bot.mpr hp
  have sym := (tensor_symmetric hx m).restrict_invariant keep
  have bd : ∀ x : P, x ≠ 0 → ∀ r : ℝ, weight ((tensorAction m X).restrict keep) x r →
      |r| ≤ m * rowMajorant X := by
    intro x hn r e
    exact tensor_eigen_bound (v := x.val) (X := X) (fun z => hn (Subtype.ext z))
      (congrArg Subtype.val e)
  obtain ⟨hi,hb,le,top⟩ := symmetric_max sym bd
  exact ⟨_,hi,hb,by linarith,top⟩

end LieMemory
