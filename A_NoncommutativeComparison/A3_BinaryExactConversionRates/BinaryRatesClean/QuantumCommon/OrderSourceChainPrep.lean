import QuantumCommon.OrderSourceChainBase

/-! A joint measure-and-prepare channel with one fixed stochastic
preparation per auxiliary input on the common symbol. The preparations
on the two private symbols fill the two residuals separately. -/
namespace QuantumCommon
open QCert Matrix BlockDiagMemory
open scoped Kronecker ComplexOrder
set_option maxHeartbeats 1800000
variable {D : ℕ} {p q t : Fin D → ℝ} {x : ℝ}

private theorem chain_common (sp : ∑ i, p i = 1) (R : Sq (Fin 2 × Fin D)) (t : Fin D → ℝ)
    (x : ℝ) :
    (∑ z, ((x:ℂ)*(p z:ℂ)) • diagLaw (chainKernel t z)) +
    (∑ z, ((1-(x:ℂ))*(p z:ℂ)) • R) =
      (1-(x:ℂ)) • R + (x:ℂ) • diagLaw (chainMean p t) := by
  simp only [mul_smul,← Finset.smul_sum,chainMean_eq,← Finset.sum_smul,
    ← Complex.ofReal_sum,sp,Complex.ofReal_one,one_smul,add_comm]

theorem chain_preparation {A B : Sq (Fin 2 × Fin D)}
    (hx : x ∈ Set.Icc (0:ℝ) 1) (hp : ∀ i, 0 < p i) (hq : ∀ i, 0 < q i)
    (sp : ∑ i, p i = 1) (sq : ∑ i, q i = 1)
    (ht : ∀ i, t i ∈ Set.Icc (0:ℝ) 1) (h₀ : ∀ i, i.val = 0 → t i = 0)
    (h₁ : ∀ i, i.val+1 = D → t i = 1)
    (ha : IsQuantumState A) (hb : IsQuantumState B)
    (hA : (A - (x:ℂ) • diagLaw (chainMean p t)).PosSemidef)
    (hB : (B - (x:ℂ) • diagLaw (chainMean q t)).PosSemidef) :
    Exact (binaryRows (crossLeft x ⊗ₖ diagLaw p) (crossRight x ⊗ₖ diagLaw q))
      (binaryRows A B) := by
  obtain ⟨P,hP,eP⟩ := residual_state hx ha (chainMean_state hp sp ht h₀ h₁) hA
  obtain ⟨Q,hQ,eQ⟩ := residual_state hx hb (chainMean_state hq sq ht h₀ h₁) hB
  let r : Fin 2 → Fin 3 × Fin D → ℂ := ![
    fun a => ![(x:ℂ),1-(x:ℂ),0] a.1 * (p a.2:ℂ),
    fun a => ![(x:ℂ),0,1-(x:ℂ)] a.1 * (q a.2:ℂ)]
  have he : binaryRows (crossLeft x ⊗ₖ diagLaw p) (crossRight x ⊗ₖ diagLaw q) =
      fun i => diagonal (r i) := by
    unfold crossLeft crossRight diagLaw
    rw [diagonal_kronecker_diagonal,diagonal_kronecker_diagonal]
    funext i
    fin_cases i <;> rfl
  rw [he,diagonal_exact_iff]
  let R (a : Fin 3 × Fin D) := ![diagLaw (chainKernel t a.2),P,Q] a.1
  refine ⟨R,?_,?_⟩
  · rintro ⟨b,z⟩
    fin_cases b
    · exact diagonal_state _ (chainKernel_nn ht z) (chainKernel_sum h₀ h₁ z)
    · exact hP
    · exact hQ
  · intro i
    fin_cases i
    · simpa [r,R,binaryRows,Fintype.sum_prod_type,Fin.sum_univ_succ] using
        (chain_common sp P t x).trans eP
    · simpa [r,R,binaryRows,Fintype.sum_prod_type,Fin.sum_univ_succ] using
        (chain_common sq Q t x).trans eQ

end QuantumCommon
