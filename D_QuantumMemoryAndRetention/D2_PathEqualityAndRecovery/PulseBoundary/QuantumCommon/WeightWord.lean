import QuantumCommon.WeightProfile

noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped ComplexOrder MatrixOrder

open scoped Kronecker
variable {ι τ : Type}
def letterWeights (p : ι → ℝ) (d : τ → ℝ) (n : ℕ)
    (x : (Fin n → ι) × τ) : ℝ := (∏ i, p (x.1 i)) * d x.2

theorem letterWeights_pos {p : ι → ℝ} {d : τ → ℝ}
    (hp : ∀ i, 0 < p i) (hd : ∀ i, 0 < d i)
    (n : ℕ) (x : (Fin n → ι) × τ) : 0 < letterWeights p d n x :=
  mul_pos (Finset.prod_pos fun _ _ => hp _) (hd _)

def splitFirst (ι τ : Type) (n : ℕ) :
    ι × ((Fin n → ι) × τ) ≃ (Fin (n+1) → ι) × τ :=
  (Equiv.prodAssoc _ _ _).symm.trans
    (Equiv.prodCongr (Fin.consEquiv (fun _ : Fin (n+1) => ι)) (Equiv.refl _))

theorem letterWeights_succ (p : ι → ℝ) (d : τ → ℝ) (n : ℕ) :
    letterWeights p d (n+1) ∘ splitFirst ι τ n =
      fun x => p x.1 * letterWeights p d n x.2 := by
  funext x
  simp only [letterWeights, Function.comp_apply, splitFirst, Equiv.trans_apply,
    Equiv.prodAssoc_symm_apply, Equiv.prodCongr_apply, Prod.map, Equiv.refl_apply,
    Fin.consEquiv_apply]
  rw [Fin.prod_univ_succ]
  simp only [Fin.cons_zero,Fin.cons_succ,mul_assoc]

theorem wordProduct_succ (Q : Matrix ι ι ℂ) (B : Matrix τ τ ℂ) (n : ℕ) :
    (tensorPowerMat Q (n+1) ⊗ₖ B).submatrix (splitFirst ι τ n) (splitFirst ι τ n) =
      Q ⊗ₖ (tensorPowerMat Q n ⊗ₖ B) := by
  ext x y
  simp only [submatrix_apply,kroneckerMap_apply,tensorPowerMat_apply,splitFirst,
    Equiv.trans_apply,Equiv.prodAssoc_symm_apply,Equiv.prodCongr_apply, Prod.map,
    Equiv.refl_apply,Fin.consEquiv_apply]
  rw [Fin.prod_univ_succ]
  simp only [Fin.cons_zero,Fin.cons_succ,mul_assoc]

theorem weight_profile_base [Fintype ι] {p : ι → ℝ} {r : ℝ} {Q T : Matrix ι ι ℂ}
    (hq : Q.PosDef) : weightProfile 0 r p Q T := by
  intro v _ hv s hs k hk
  have he : ∃ i, v i ≠ 0 ∧ (Q *ᵥ v) i ≠ 0 := by
    by_contra! h
    apply (hq.dotProduct_mulVec_pos hv).ne'
    apply Finset.sum_eq_zero
    intro i _
    by_cases hi : v i = 0
    · simp [hi]
    · simp [h i hi]
  obtain ⟨i,hi,ho⟩ := he
  exact ⟨i,by simp [Nat.eq_zero_of_le_zero hk, hs i hi],ho⟩

theorem max_ratio_empty (p : ι → ℝ) {d : τ → ℝ}
    (Q : Matrix ι ι ℂ) {B : Matrix τ τ ℂ} {R : ℝ}
    (hm : maximalRatio d B R) :
    maximalRatio (letterWeights p d 0) (tensorPowerMat Q 0 ⊗ₖ B) R := by
  obtain ⟨⟨i,j,hij,he⟩,hu⟩ := hm
  let w : Fin 0 → ι := Fin.elim0
  constructor
  · refine ⟨(w,i),(w,j),?_,?_⟩
    · simpa [tensorPowerMat_apply] using hij
    · simpa [letterWeights] using he
  · rintro ⟨x,i⟩ ⟨y,j⟩ h
    simp [tensorPowerMat_apply] at h
    simpa [letterWeights] using hu i j h

end QuantumCommon
