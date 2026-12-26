import QuantumCommon.OrderSourceChainPrep
import QuantumCommon.OrderSourceSharedBase

/-! A one-copy conversion with exactly D auxiliary levels. No extra
quantum or classical flag is retained by the catalyst. -/
namespace QuantumCommon
open QCert Matrix BlockDiagMemory
open scoped Kronecker ComplexOrder
set_option maxHeartbeats 1600000
variable {D : ℕ} {p q t : Fin D → ℝ} {x : ℝ}

private def chainLetter (I : Type) : (Fin 1 → I) ≃ I where
  toFun z := z 0
  invFun i := fun _ => i
  left_inv z := funext fun j => congrArg z (Subsingleton.elim 0 j)
  right_inv _ := rfl

private theorem chain_relabel {I : Type} (A : Sq I) (K : Sq (Fin D)) :
    let e := (chainLetter I).prodCongr (Equiv.refl (Fin D))
    (A ⊗ₖ K).submatrix e e = tensorPowerMat A 1 ⊗ₖ K := by
  ext a b
  simp [chainLetter,tensorPowerMat_apply]

private theorem chain_shared (hp : ∀ i, 0 < p i) (hq : ∀ i, 0 < q i)
    (sp : ∑ i, p i = 1) : SharedRange (diagLaw p) (diagLaw q) := by
  apply shared_factor_iff.mpr
  refine ⟨1,diagLaw (fun i => p i/q i),?_,?_⟩
  · rw [Matrix.mul_one,diagLaw,diagLaw,diagLaw,diagonal_mul_diagonal]
    congr 1
    funext i
    rw [← Complex.ofReal_mul,mul_div_cancel₀ _ (hq i).ne']
  · rw [Matrix.mul_one,(diagonal_state p (fun i => (hp i).le) sp).2]
    exact one_ne_zero

theorem source_chain (hx : x ∈ Set.Ioo (0:ℝ) 1) (hp : ∀ i, 0 < p i) (hq : ∀ i, 0 < q i)
    (sp : ∑ i, p i = 1) (sq : ∑ i, q i = 1)
    (ht : ∀ i, t i ∈ Set.Icc (0:ℝ) 1) (h₀ : ∀ i, i.val = 0 → t i = 0)
    (h₁ : ∀ i, i.val+1 = D → t i = 1)
    (h : ∀ i j : Fin D, i.val+1 = j.val →
      x*p j*t j ≤ (1/5)*p i ∧ x*q j*t j ≤ (4/5)*q i ∧
      x*p i*(1-t i) ≤ (4/5)*p j ∧ x*q i*(1-t i) ≤ (1/5)*q j) :
    let K := diagonal (fun i => (p i:ℂ))
    let L := diagonal (fun i => (q i:ℂ))
    IsQuantumState K ∧ IsQuantumState L ∧ SharedRange K L ∧
      fixedBlocks (crossPair x x) (binaryRows criticalA criticalB) (binaryRows K L) 1 1 := by
  have hk := diagonal_state p (fun i => (hp i).le) sp
  have hl := diagonal_state q (fun i => (hq i).le) sq
  refine ⟨hk,hl,chain_shared hp hq sp,?_⟩
  have ha : IsQuantumState (criticalA ⊗ₖ diagLaw p) :=
    ⟨criticalA_state.1.kronecker hk.1,by rw [trace_kronecker,criticalA_state.2,hk.2,one_mul]⟩
  have hb : IsQuantumState (criticalB ⊗ₖ diagLaw q) :=
    ⟨criticalB_state.1.kronecker hl.1,by rw [trace_kronecker,criticalB_state.2,hl.2,one_mul]⟩
  have hA := chainMean_bound hp (show (4/5:ℝ) ∈ Set.Icc 0 1 by constructor <;> norm_num)
    (fun i j he => (h i j he).2.2.1) (fun i j he => by
      rw [show (1-4/5:ℝ) = 1/5 by norm_num]; exact (h i j he).1)
  have hB := chainMean_bound hq (show (1/5:ℝ) ∈ Set.Icc 0 1 by constructor <;> norm_num)
    (fun i j he => (h i j he).2.2.2) (fun i j he => by
      rw [show (1-1/5:ℝ) = 4/5 by norm_num]; exact (h i j he).2.1)
  have hc := chain_preparation ⟨hx.1.le,hx.2.le⟩ hp hq sp sq ht h₀ h₁ ha hb hA hB
  obtain ⟨Φ,hΦ⟩ := (common_relabel_iff
    ((chainLetter (Fin 3)).prodCongr (Equiv.refl (Fin D)))
    ((chainLetter (Fin 2)).prodCongr (Equiv.refl (Fin D)))
    (binaryRows (crossLeft x ⊗ₖ diagLaw p) (crossRight x ⊗ₖ diagLaw q))
    (binaryRows (criticalA ⊗ₖ diagLaw p) (criticalB ⊗ₖ diagLaw q))).mp hc
  refine ⟨Φ,fun i => ?_⟩
  fin_cases i
  · have g := hΦ 0
    simp only [binaryRows,Matrix.cons_val_zero,chain_relabel] at g
    exact g
  · have g := hΦ 1
    simp only [binaryRows,Matrix.cons_val_one,Matrix.cons_val_zero,chain_relabel] at g
    exact g

end QuantumCommon
