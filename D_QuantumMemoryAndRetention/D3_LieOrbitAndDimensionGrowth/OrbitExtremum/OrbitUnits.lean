import OrbitCeiling

noncomputable section
namespace LieMemory
open Matrix Module
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator

theorem unit_basis (d : ℕ) :
    ∃ (Z : Space d) (b : Basis (Fin (d*d)) ℂ (Space d)) (ω : Fin (d*d) → ℝ),
      Z.IsHermitian ∧ Monotone ω ∧
      (∀ i, Z * b i - b i * Z = (ω i : ℂ) • b i) ∧
      (∀ i, ω i = 0 → ∀ j, ω j = 0 → Commute (b i) (b j)) ∧
      Fintype.card {i // ω i < 0} = d*(d-1)/2 ∧ (∀ i, ω i < 0 → b i * b i = 0) := by
  let Z : Space d := diagonal (fun i => (i.val : ℂ))
  let Δ (p : Fin d × Fin d) := (p.1.val : ℝ) - p.2.val
  let g := Δ ∘ finProdFinEquiv.symm
  let s : Fin (d*d) ≃ Fin d × Fin d := (Tuple.sort g).trans finProdFinEquiv.symm
  let ω := Δ ∘ s
  let b := (Matrix.stdBasis ℂ (Fin d) (Fin d)).reindex s.symm
  have bs (i) : b i = single (s i).1 (s i).2 1 := by
    rw [Basis.reindex_apply,Equiv.symm_symm]
    exact Matrix.stdBasis_eq_single _ _ _
  have neg (i) : ω i < 0 ↔ (s i).1 < (s i).2 := by
    simp only [ω,Function.comp_apply,Δ,sub_neg,Nat.cast_lt,Fin.lt_def]
  have zero (i) (h : ω i = 0) : (s i).1 = (s i).2 := by
    apply Fin.ext
    exact_mod_cast sub_eq_zero.mp (show ((s i).1.val : ℝ) - (s i).2.val = 0 from h)
  refine ⟨Z,b,ω,?_,Tuple.monotone_sort g,?_,?_,?_,?_⟩
  · rw [IsHermitian]
    ext i j
    by_cases h : i = j
    · subst j
      simp [Z]
    simp [Z,h,Ne.symm h]
  · intro i
    rw [bs]
    ext j k
    rw [Matrix.sub_apply,diagonal_mul,mul_diagonal,Matrix.smul_apply,single_apply]
    split_ifs with h
    · obtain ⟨rfl,rfl⟩ := h
      simp [ω,Δ]
    simp
  · intro i hi j hj
    rw [bs,bs,zero _ hi,zero _ hj]
    by_cases h : (s i).2 = (s j).2
    · rw [h]
    change _ * _ = _ * _
    rw [single_mul_single_of_ne _ _ _ _ h,single_mul_single_of_ne _ _ _ _ (Ne.symm h)]
  · have eq := Fintype.card_congr (Equiv.subtypeEquiv s (q := fun p => p.1 < p.2) neg)
    have dim := edge_dim d
    rw [← finrank_mul_finrank ℝ ℂ (Edge d → ℂ),Complex.finrank_real_complex,
      finrank_pi] at dim
    change Fintype.card {i // ω i < 0} = Fintype.card (Edge d) at eq
    omega
  · intro i hi
    rw [bs]
    exact single_mul_single_of_ne _ _ _ _ (ne_of_lt ((neg i).mp hi)).symm _

end LieMemory