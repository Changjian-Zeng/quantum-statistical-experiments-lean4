import DcMix

namespace DirectionalCalibration
open QuantumCommon Matrix QCert BlockDiagMemory Filter Topology Finset
open scoped ComplexOrder MatrixOrder Kronecker
variable {T I J : Type} [Fintype T] [DecidableEq T] [Fintype I] [DecidableEq I]
  [Fintype J] [DecidableEq J] {X : T → Sq I} {Y V : T → Sq J}
local notation "Tag" => (Unit ⊕ T)
variable {m : T → (Unit ⊕ T) → ℝ} {u δ : ℝ} {Z : T → Sq J}
local notation "Miss" => (Matrix.single (Sum.inl () : Tag) (Sum.inl ()) (1 : ℂ))
local notation "Mat" => (Matrix T T ℝ)

omit [DecidableEq I] [DecidableEq J] in
theorem row_trace (hm : BasisLaw X m) (hy : ∀ i, IsQuantumState (Y i))
    (hz : ∀ i, (Z i).trace = 0) (hu : u ∈ Set.Ioc (0:ℝ) 1) (δ : ℝ) (i : T) :
    Matrix.trace (RowFix m Y u δ Z i) = ↑(∑ j, Win (Blend m u) i j) := by
  have hp := blend_law hm hu
  have hp' := (diagonal_state _ (hp.1 i) (hp.2.1 i)).2
  have h₀ : (diagLaw (Blend m 0 i)).trace = 1 := by
    simp [trace,Matrix.diag,diagLaw,apply_ite Complex.ofReal]
  have h₁ := hp.2.1 i
  rw [Fintype.sum_sum_type,Fintype.sum_unique] at h₁
  change _ = ((∑ j, Blend m u i (.inr j) : ℝ) : ℂ)
  rw [show (∑ j, Blend m u i (.inr j)) = 1 - Blend m u i (.inl ()) from eq_sub_of_add_eq' h₁]
  dsimp only
  simp only [trace_sub,trace_add,trace_smul,trace_kronecker,h₀]
  simp only [(hy i).2,hz,
    hp',(diagonal_state _ (hm.1 i) (hm.2.1 i)).2,(flag_state _).2,
    smul_zero,mul_zero,sub_zero,mul_one,sub_self,add_zero,
    Complex.real_smul,Complex.ofReal_sub,Complex.ofReal_one]

omit [DecidableEq I] [DecidableEq J] in
theorem reset_trace (hm : BasisLaw X m) (hy : ∀ i, IsQuantumState (Y i))
    (hz : ∀ i, (Z i).trace = 0) (hu : u ∈ Set.Ioc (0:ℝ) 1)
    (hinv : IsUnit (Win (Blend m u)).det) (δ : ℝ) (i : T) :
    Matrix.trace (ResetRows m Y u δ Z i) = 1 := by
  let P := Win (Blend m u)
  have hh : (∑ j, P⁻¹ i j * ∑ t, P j t) = 1 := by
    have hh' := congrFun (show P⁻¹ *ᵥ (P *ᵥ fun _ => (1:ℝ)) = fun _ => 1 by
      rw [mulVec_mulVec,Matrix.nonsing_inv_mul P hinv,one_mulVec]) i
    simpa [Matrix.mulVec,dotProduct] using hh'
  change (reportMix P⁻¹ (RowFix m Y u δ Z) i).trace = _
  simp only [reportMix,trace_sum,trace_smul,row_trace hm hy hz hu,smul_eq_mul]
  change (∑ j, (P⁻¹ i j : ℂ) * (↑(∑ t, P j t) : ℂ)) = 1
  rw [← Complex.ofReal_one]
  simp only [← Complex.ofReal_mul, ← Complex.ofReal_sum, hh]

omit [Fintype T] [Fintype J] [DecidableEq J] in
theorem diag_hermitian (p : T → ℝ) :
    (diagLaw p).IsHermitian := by
  ext i j
  simp [diagLaw,diagonal_apply,eq_comm]
  split <;> simp_all

omit [DecidableEq I] [Fintype J] [DecidableEq J] in
theorem reset_hermitian (m : T → Tag → ℝ) (hy : ∀ i, (Y i).IsHermitian)
    (hz : ∀ i, (Z i).IsHermitian) (u δ : ℝ) (i : T) :
    (ResetRows m Y u δ Z i).IsHermitian := by
  have h (j : T) : (RowFix m Y u δ Z j)ᴴ = RowFix m Y u δ Z j := by
    dsimp only
    simp only [conjTranspose_add,conjTranspose_sub,conjTranspose_smul,
      conjTranspose_kronecker,(diag_hermitian _).eq,(hy j).eq,(hz j).eq,
      (flag_state _).1.isHermitian.eq,star_trivial]
  change (reportMix _ _ i)ᴴ = _
  simp only [reportMix,conjTranspose_sum,conjTranspose_smul,h,Complex.star_def,Complex.conj_ofReal]

end DirectionalCalibration
