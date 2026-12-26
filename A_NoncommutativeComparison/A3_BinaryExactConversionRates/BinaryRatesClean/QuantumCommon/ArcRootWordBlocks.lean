import QuantumCommon.ArcRootWordSpectrum

/-! A nonzero block column in the algebra detects each Choi eigenvalue. -/
noncomputable section
namespace QuantumCommon
open Matrix QCert
open scoped ComplexOrder
set_option maxHeartbeats 1800000
variable {I J τ : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    {X : τ → Sq I} {Y : τ → Sq J} {u : τ}

private theorem arcRootLink_sum (B : I → Sq J)
    (h : ∀ i, ∃ A, ArcRootLink X Y u A (B i)) :
    ∃ A, ArcRootLink X Y u A (∑ i, B i) := by
  choose A ha using h
  have he (s : Finset I) : ArcRootLink X Y u (∑ i ∈ s, A i) (∑ i ∈ s, B i) := by
    induction s using Finset.induction_on with
    | empty => rw [Finset.sum_empty,Finset.sum_empty]; exact .zero
    | @insert i s hn ih =>
      rw [Finset.sum_insert hn,Finset.sum_insert hn]
      exact (ha i).add ih
  exact ⟨_,he Finset.univ⟩

theorem arcRoot_choi_column (T : Sq I →ₗ[ℂ] Sq J)
    (hg : ∀ H, ∃ A, ArcRootLink X Y u A (T H)) (hc : (choiOnPairs T).IsHermitian)
    (w : I × J) : ∃ Z : I → Sq J, (∀ i, ∃ A, ArcRootLink X Y u A (Z i)) ∧
      (∃ i, Z i ≠ 0) ∧ ∀ i, (∑ j, T (Matrix.single i j 1) * Z j) =
        (hc.eigenvalues w : ℂ) • Z i := by
  let b (P : Sq (I × J)) (i j : I) := P.submatrix (Prod.mk i) (Prod.mk j)
  have hb (P : Sq (I × J)) (i j : I) :
      b (choiOnPairs T * P) i j = ∑ k, T (Matrix.single i k 1) * b P k j := by
    ext a c
    simp only [b,Matrix.submatrix_apply,Matrix.mul_apply,Fintype.sum_prod_type,
      Matrix.sum_apply,choiOnPairs,Matrix.of_apply]
  let S (P : Sq (I × J)) := ∀ i j, ∃ A, ArcRootLink X Y u A (b P i j)
  have h₁ : S 1 := by
    intro i j
    by_cases h : i = j
    · subst j
      have he : b 1 i i = 1 := by ext a c; simp [b,Matrix.one_apply]
      rw [he]
      exact ⟨1,.one⟩
    have he : b 1 i j = 0 := by ext a c; simp [b,h]
    rw [he]
    exact ⟨0,.zero⟩
  have hs (P : Sq (I × J)) (c : ℂ) (hp : S P) : S (choiOnPairs T * P - c • P) := by
    intro i j
    change ∃ A, ArcRootLink X Y u A (b (choiOnPairs T * P) i j - c • b P i j)
    rw [hb]
    obtain ⟨A,hA⟩ := hp i j
    have h (k : I) : ∃ M, ArcRootLink X Y u M (T (Matrix.single i k 1) * b P k j) := by
      obtain ⟨_,e⟩ := hg (Matrix.single i k 1)
      obtain ⟨_,g⟩ := hp k j
      exact ⟨_,e.mul g⟩
    obtain ⟨_,e⟩ := arcRootLink_sum _ h
    exact ⟨_,e.sub (hA.smul c)⟩
  obtain ⟨P,hp,hn,he⟩ := arcRoot_spectral_slice hc S h₁ hs w
  obtain ⟨i,j,hn'⟩ : ∃ i j, b P i j ≠ 0 := by
    by_contra! h
    apply hn
    ext ⟨i,a⟩ ⟨j,c⟩
    exact congrArg (fun M : Sq J => M a c) (h i j)
  refine ⟨fun k => b P k j,fun k => hp k j,⟨i,hn'⟩,?_⟩
  intro k
  rw [← hb,he]
  rfl

end QuantumCommon
