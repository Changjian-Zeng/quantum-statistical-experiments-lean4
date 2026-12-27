import Delivery

noncomputable section
namespace LieMemory
open Matrix BlockDiagMemory QuantumCommon
open scoped MatrixOrder ComplexOrder

theorem frame_exact {h d k : ℕ} {X : Fin h → Space d} {Z : Fin h → Space k}
    {J : Matrix (Fin d) (Fin k) ℂ} (hj : Jᴴ * J = 1) (hz : ∀ i, IsFaithfulState (Z i))
    (a : Fin h) (he : ∀ i, X i = J * Z i * Jᴴ) : Exact X Z ∧ Exact Z X := by
  have hk : k ≠ 0 := by
    intro h
    subst k
    have h' := (hz a).2
    simp [Matrix.trace] at h'
  let _ : NeZero k := ⟨hk⟩
  let P := 1 - J * Jᴴ
  have hp : Pᴴ * P = P := by
    unfold P
    rw [conjTranspose_sub,conjTranspose_mul,conjTranspose_one,conjTranspose_conjTranspose,
      Matrix.sub_mul,Matrix.one_mul,Matrix.mul_sub,Matrix.mul_one,Matrix.mul_assoc J Jᴴ,
      ← Matrix.mul_assoc Jᴴ,hj,Matrix.one_mul,sub_self,sub_zero]
  have hpj : P * J = 0 := by
    rw [show P = 1 - J * Jᴴ from rfl,Matrix.sub_mul,Matrix.one_mul,
      Matrix.mul_assoc,hj,Matrix.mul_one,sub_self]
  let S := CPTPMap.depolarizing (Fin d) (Fin k)
  let K : Fin (S.krausLen + 1) → Matrix (Fin k) (Fin d) ℂ :=
    Fin.cons Jᴴ (fun j => S.kraus j * P)
  have ht : ∑ j, (K j)ᴴ * K j = 1 := by
    rw [Fin.sum_univ_succ]
    simp only [K,Fin.cons_zero,Fin.cons_succ,conjTranspose_conjTranspose]
    rw [kraus_gram,hp]
    exact add_sub_cancel _ _
  let Φ : CPTPMap (Fin d) (Fin k) := ⟨⟨_,K⟩,ht⟩
  let Ψ : CPTPMap (Fin k) (Fin d) := {
    krausLen := 1
    kraus := fun _ => J
    trace_preserving := by simp [hj] }
  constructor
  · refine ⟨Φ,fun i => ?_⟩
    rw [he,kraus_outputs,Fin.sum_univ_succ]
    simp only [Φ,K,Fin.cons_zero,Fin.cons_succ,Matrix.mul_assoc _ P J,hpj,Matrix.mul_zero,
      Matrix.zero_mul,Finset.sum_const_zero,add_zero,hj,Matrix.one_mul,conjTranspose_one,Matrix.mul_one]
  refine ⟨Ψ,fun i => ?_⟩
  simp [CPTPMap.apply,CPMap.apply,Ψ,he i]

end LieMemory
