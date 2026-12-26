import ColumnForm

noncomputable section
namespace JointTransport
open Matrix NormedSpace
open scoped MatrixOrder ComplexOrder Kronecker
set_option maxHeartbeats 1500000

variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

def HasKraus (T : Sq I →ₗ[ℂ] Sq J) (K : I × J → Matrix J I ℂ) : Prop :=
  ∀ H, T H = ∑ r, K r * H * (K r)ᴴ

def CompletelyPositive (T : Sq I →ₗ[ℂ] Sq J) : Prop :=
  ∀ (L : Type) [Fintype L] [DecidableEq L] (P : Sq (L × I)), P.PosSemidef →
    (Matrix.of fun i j : L × J =>
      T (P.submatrix (Prod.mk i.1) (Prod.mk j.1)) i.2 j.2).PosSemidef

def Channel (T : Sq I →ₗ[ℂ] Sq J) : Prop :=
  (∀ A, (T A).trace = A.trace) ∧ CompletelyPositive T ∧
    ∃ K, HasKraus T K ∧ ∑ r, (K r)ᴴ * K r = 1

omit [DecidableEq I] [DecidableEq J] in
theorem kraus_positive (T : Sq I →ₗ[ℂ] Sq J) (K : I × J → Matrix J I ℂ)
    (hk : HasKraus T K) : CompletelyPositive T := by
  intro L _ _ M hM
  let B := fun r => (1 : Sq L) ⊗ₖ K r
  have entry (r : I × J) (a b : L) (i j : J) :
      (B r * M * (B r)ᴴ) (a, i) (b, j) =
      (K r * (M.submatrix (Prod.mk a) (Prod.mk b)) * (K r)ᴴ) i j := by
    simp [B, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply,
      ite_mul, apply_ite]
  have he : Matrix.of (fun i j : L × J =>
      T (M.submatrix (Prod.mk i.1) (Prod.mk j.1)) i.2 j.2) =
      ∑ r, B r * M * (B r)ᴴ := by
    ext ⟨a, i⟩ ⟨b, j⟩
    rw [Matrix.of_apply, hk, Matrix.sum_apply, Matrix.sum_apply]
    exact Finset.sum_congr rfl fun r _ => (entry r a b i j).symm
  rw [he]
  exact Matrix.posSemidef_sum _ fun r _ => hM.mul_mul_conjTranspose_same (B r)

omit [Fintype J] [DecidableEq J] in
theorem sandwich_unit (K : Matrix J I ℂ) (a b : I) (i j : J) :
    (K * Matrix.single a b (1 : ℂ) * Kᴴ) i j = K i a * star (K j b) := by
  simp [Matrix.mul_apply, Matrix.single_apply, ite_and, mul_ite, ite_mul]

theorem from_choi (T : Sq I →ₗ[ℂ] Sq J) (h : (choi T).PosSemidef) :
    ∃ K, HasKraus T K := by
  let V := CFC.sqrt (choi T)
  have hv : V.IsHermitian := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)).1
  have hvv : V * Vᴴ = choi T := by
    rw [hv.eq]
    exact CFC.sqrt_mul_sqrt_self _ h.nonneg
  let K : I × J → Matrix J I ℂ := fun r => Matrix.of fun j i => V (i, j) r
  have unit (a b : I) : T (Matrix.single a b 1) =
      ∑ r, K r * Matrix.single a b (1 : ℂ) * (K r)ᴴ := by
    ext i j
    change (choi T) (a, i) (b, j) = _
    rw [Matrix.sum_apply, ← hvv, Matrix.mul_apply]
    apply Finset.sum_congr rfl
    intro r _
    rw [sandwich_unit]
    rfl
  refine ⟨K, ?_⟩
  intro H
  have expand : (∑ a, ∑ b, (H a b) • Matrix.single a b (1 : ℂ)) = H := by
    ext i j
    simp [Matrix.sum_apply, Matrix.single_apply, ite_and]
  rw [← expand]
  simp only [map_sum, map_smul, unit, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul,
    Matrix.smul_mul, Finset.smul_sum]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.sum_comm]

omit [DecidableEq J] in
theorem normalized (T : Sq I →ₗ[ℂ] Sq J) (K : I × J → Matrix J I ℂ)
    (hk : HasKraus T K) (ht : ∀ A, (T A).trace = A.trace) :
    ∑ r, (K r)ᴴ * K r = 1 := by
  have test (A : Sq I) : ((∑ r, (K r)ᴴ * K r) * A).trace = A.trace := by
    rw [← ht A, hk A, trace_sum, Matrix.sum_mul, trace_sum]
    exact Finset.sum_congr rfl fun r _ => (trace_mul_cycle (K r) A _).symm
  have entry (A : Sq I) (a b : I) : (A * Matrix.single b a (1 : ℂ)).trace = A a b := by
    simp [Matrix.trace, Matrix.mul_apply, Matrix.single_apply, ite_and, mul_ite]
  ext a b
  rw [← entry (∑ r, (K r)ᴴ * K r) a b, ← entry (1 : Sq I) a b, test, Matrix.one_mul]

theorem channel_of_choi (T : Sq I →ₗ[ℂ] Sq J)
    (ht : ∀ A, (T A).trace = A.trace) (hp : (choi T).PosSemidef) : Channel T := by
  obtain ⟨K, hk⟩ := from_choi T hp
  exact ⟨ht, kraus_positive T K hk, K, hk, normalized T K hk ht⟩

end JointTransport