import QuantumCommon.FcRows

/-! One isometric branch and a readout of the orthogonal complement. -/
noncomputable section
namespace QuantumCommon
open Matrix QCert BlockDiagMemory
open scoped ComplexOrder
set_option maxHeartbeats 1800000

variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

theorem fcPow_residual (V : Matrix I J ℂ) (hv : Vᴴ * V = 1)
    {A : Sq I} {B : Sq J} (ha : A.IsHermitian) (he : A * V = V * B) :
    (1 - V * Vᴴ) * A * (1 - V * Vᴴ)ᴴ = A - V * B * Vᴴ := by
  have hz : (1 - V * Vᴴ) * A * V = 0 := by
    rw [Matrix.mul_assoc,he,← Matrix.mul_assoc,Matrix.sub_mul,Matrix.one_mul,
      Matrix.mul_assoc V Vᴴ,hv,Matrix.mul_one,sub_self,Matrix.zero_mul]
  have ht := congrArg Matrix.conjTranspose hz
  rw [conjTranspose_mul,conjTranspose_mul,ha.eq,conjTranspose_zero] at ht
  rw [Matrix.sub_mul,Matrix.one_mul,Matrix.sub_mul,Matrix.mul_assoc V Vᴴ,
    Matrix.mul_assoc V,Matrix.mul_assoc Vᴴ,ht,Matrix.mul_zero,sub_zero,
    conjTranspose_sub,conjTranspose_one,conjTranspose_mul,conjTranspose_conjTranspose,
    Matrix.mul_sub,Matrix.mul_one,← Matrix.mul_assoc,he]

omit [Fintype J] in
theorem fcPow_single (A : Sq I) (x : I) (j : J) :
    single j x (1 : ℂ) * A * (single j x (1 : ℂ))ᴴ = A x x • single j j (1 : ℂ) := by
  ext a b
  by_cases h : j = a <;> by_cases k : j = b <;>
    simp [Matrix.mul_apply,Matrix.single_apply,h,k,ite_and,mul_ite,ite_mul]

/-- A single channel reads a basis label only in the complementary branch. -/
theorem fcPow_read (V : Matrix I J ℂ) (hv : Vᴴ * V = 1) (g : I → Fin 2) :
    ∃ T : CPTPMap I (J ⊕ Fin 2), ∀ (A : Sq I) (B : Sq J) (i : Fin 2),
      A.IsHermitian → A * V = V * B →
      (∀ x, g x ≠ i → (A - V * B * Vᴴ) x x = 0) →
      T.apply A = fromBlocks B 0 0 ((A.trace - B.trace) • Matrix.single i i 1) := by
  let P := 1 - V * Vᴴ
  let K := fromRows Vᴴ (0 : Matrix (Fin 2) I ℂ)
  let L (x : I) := Matrix.single (Sum.inr (α := J) (g x)) x (1 : ℂ) * P
  have hp : Pᴴ * P = P := by
    unfold P
    rw [conjTranspose_sub,conjTranspose_one,conjTranspose_mul,conjTranspose_conjTranspose,
      Matrix.sub_mul,Matrix.one_mul,Matrix.mul_sub,Matrix.mul_one,← Matrix.mul_assoc,
      Matrix.mul_assoc V Vᴴ V,hv,Matrix.mul_one,sub_self,sub_zero]
  have hk : Kᴴ * K = V * Vᴴ := by
    simp [K,conjTranspose_fromRows_eq_fromCols_conjTranspose,fromCols_mul_fromRows]
  have hl (x : I) : (L x)ᴴ * L x = Pᴴ * single x x (1 : ℂ) * P := by
    unfold L
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_single, star_one,
      ← Matrix.mul_assoc, Matrix.mul_assoc Pᴴ, single_mul_single_same, one_mul]
  let D : CPMap I (J ⊕ Fin 2) := ⟨1,fun _ => K⟩
  let E : CPMap I (J ⊕ Fin 2) := ⟨Fintype.card I,fun r => L ((Fintype.equivFin I).symm r)⟩
  have hs : D.krausSum + E.krausSum = 1 := by
    unfold CPMap.krausSum D E
    dsimp only
    rw [← (Fintype.equivFin I).sum_comp]
    simp only [Equiv.symm_apply_apply,hl,← Matrix.sum_mul,← Matrix.mul_sum,
      Matrix.sum_single_one,Matrix.mul_one,hp,hk,Finset.sum_const,Finset.card_univ,
      Fintype.card_fin,one_smul]
    exact add_sub_cancel _ _
  obtain ⟨T,ht⟩ := merge_cp_branches D E hs
  refine ⟨T,fun A B i ha he hz => ?_⟩
  let R := A - V * B * Vᴴ
  have hr : P * A * Pᴴ = R := fcPow_residual V hv ha he
  have hall (x : I) : L x * A * (L x)ᴴ =
      R x x • single (Sum.inr (α := J) i) (Sum.inr i) (1 : ℂ) := by
    unfold L
    rw [conjTranspose_mul,Matrix.mul_assoc _ P A,← Matrix.mul_assoc,
      Matrix.mul_assoc _ (P * A) Pᴴ,hr,fcPow_single]
    by_cases hi : g x = i
    · rw [hi]
    · rw [show R x x = 0 from hz x hi,zero_smul,zero_smul]
  have tr : R.trace = A.trace - B.trace := by
    unfold R
    rw [trace_sub,trace_mul_cycle,hv,Matrix.one_mul]
  have hd : D.apply A = fromBlocks B 0 0 (0 : Sq (Fin 2)) := by
    change (∑ _ : Fin 1, K * A * Kᴴ) = _
    have hm : Vᴴ * A * V = B := by
      rw [Matrix.mul_assoc,he,← Matrix.mul_assoc,hv,Matrix.one_mul]
    simp only [K,Finset.sum_const,Finset.card_univ,Fintype.card_fin,one_smul]
    rw [fromRows_mul,conjTranspose_fromRows_eq_fromCols_conjTranspose,fromRows_mul_fromCols]
    simp [hm]
  have he' : E.apply A = (A.trace - B.trace) •
      single (Sum.inr (α := J) i) (Sum.inr i) (1 : ℂ) := by
    unfold CPMap.apply E
    dsimp only
    rw [← (Fintype.equivFin I).sum_comp]
    simp only [Equiv.symm_apply_apply,hall,← Finset.sum_smul]
    rw [← tr]
    rfl
  rw [ht,hd,he']
  ext a b
  cases a <;> cases b <;> simp [Matrix.single_apply]

end QuantumCommon
