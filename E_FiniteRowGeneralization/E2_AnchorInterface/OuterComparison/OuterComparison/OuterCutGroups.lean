import OuterComparison.OuterCut

/-! Orthogonal exterior groups reveal a deterministic label conditional
on the exterior outcome. Coherences with the anchor subspace are allowed. -/
namespace QuantumCommon
open Matrix QCert
open scoped ComplexOrder

theorem outer_cut_groups {I G τ : Type} [Fintype I] [DecidableEq I]
    [Fintype G] [DecidableEq G] {P : Sq I} {X : τ → Sq I} {E : G → Sq I} {g : τ → G}
    (hp : P.IsHermitian) (_ep : P * P = P)
    (he : ∀ a, (E a).IsHermitian) (ee : ∀ a, E a * E a = E a)
    (orth : ∀ a b, a ≠ b → E a * E b = 0) (sub : ∀ a, P * E a = E a)
    (hit : ∀ i, E (g i) * (P * X i * P) = P * X i * P) :
    (∀ a, (E a).PosSemidef) ∧ (1 - ∑ a, E a).PosSemidef ∧
    ∀ i a, (X i * E a).trace.re = if a = g i then (P * X i * P).trace.re else 0 := by
  have right (a) : E a * P = E a := by
    have h := congrArg Matrix.conjTranspose (sub a)
    rwa [conjTranspose_mul,(he a).eq,hp.eq] at h
  have hs : (∑ a, E a).IsHermitian := by
    rw [IsHermitian,conjTranspose_sum]
    exact Finset.sum_congr rfl fun i _ => (he i).eq
  have es : (∑ a, E a) * (∑ a, E a) = ∑ a, E a := by
    rw [Matrix.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Matrix.mul_sum,Finset.sum_eq_single a,ee]
    · exact fun b _ h => orth a b (Ne.symm h)
    · simp
  refine ⟨fun a => ?_,outer_complement_psd hs es,fun i a => ?_⟩
  · have h := posSemidef_self_mul_conjTranspose (E a)
    rwa [(he a).eq,ee] at h
  have e : (E a * (P * X i * P)).trace = (X i * E a).trace := by
    rw [← Matrix.mul_assoc,trace_mul_cycle,sub,← Matrix.mul_assoc,right,trace_mul_comm]
  rw [← e]
  split
  · next h => rw [h,hit]
  · next h => rw [← hit i,← Matrix.mul_assoc,orth _ _ h,Matrix.zero_mul,trace_zero,Complex.zero_re]

end QuantumCommon
