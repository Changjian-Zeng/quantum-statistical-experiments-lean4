import QuantumCommon.IndexDegreeOrientation
import QuantumCommon.IndexDegreeExact

/-! One ordered pair of noncommuting rows tests the orientation of the whole family. -/
noncomputable section
namespace QuantumCommon
open Matrix QCert BlockDiagMemory
open scoped ComplexOrder
variable {A B Z U : Sq (Fin 2)}

private theorem indexDegree_move (hz : Z.trace = 0) (ha : (A * Z).trace = 0) :
    Z * A = A.trace • Z - A * Z := by
  have h := indexDegree_anticommute hz A
  rw [ha, zero_smul, add_zero, add_comm] at h
  exact eq_sub_of_add_eq h

/-- The trace pairings with the identity, two noncommuting matrices and their
ordered product determine a Hermitian matrix. -/
theorem indexDegree_triple_zero (hne : ¬ Commute A B) (hh : Z.IsHermitian)
    (hz : Z.trace = 0) (ha : (A * Z).trace = 0) (hb : (B * Z).trace = 0)
    (ht : (A * B * Z).trace = 0) : Z = 0 := by
  by_contra h
  obtain ⟨c,hc,hs⟩ := indexDegree_traceless_square hz hh h
  let K := A * B - B * A
  have hm : Z * K = K * Z := by
    unfold K
    rw [Matrix.mul_sub, Matrix.sub_mul, ← Matrix.mul_assoc, ← Matrix.mul_assoc Z B A,
      indexDegree_move hz ha, indexDegree_move hz hb]
    simp only [Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_assoc, indexDegree_move hz ha,
      indexDegree_move hz hb, Matrix.mul_sub, Matrix.mul_smul, smul_sub, smul_smul]
    rw [mul_comm (Matrix.trace A) (Matrix.trace B)]
    abel
  have hk : K.trace = 0 := by unfold K; rw [trace_sub, trace_mul_comm,sub_self]
  have hk' : (K * Z).trace = 0 := by
    have hu : (B * A * Z).trace = 0 := by
      rw [trace_mul_cycle, indexDegree_move hz hb, Matrix.sub_mul, Matrix.smul_mul,
        trace_sub, trace_smul, trace_mul_comm Z A, ha, smul_zero,
        trace_mul_cycle, ht, sub_self]
    unfold K
    rw [Matrix.sub_mul, trace_sub, ht, hu, sub_self]
  have he := indexDegree_anticommute hz K
  rw [hm,hk,hk',zero_smul,zero_smul,zero_add,← two_smul ℂ] at he
  have hzero := (smul_eq_zero.mp he).resolve_left two_ne_zero
  have hf := congrArg (fun M : Sq (Fin 2) => M * Z) hzero
  simp only [Matrix.mul_assoc, hs, Matrix.mul_smul, Matrix.mul_one, Matrix.zero_mul] at hf
  exact hne (sub_eq_zero.mp ((smul_eq_zero.mp hf).resolve_left (Complex.ofReal_ne_zero.mpr hc.ne')))

theorem indexDegree_unitary_triple (hu : Uᴴ * U = 1) (A B C : Sq (Fin 2)) :
    (U * A * Uᴴ * (U * B * Uᴴ) * (U * C * Uᴴ)).trace = (A * B * C).trace := by
  simp only [← Matrix.mul_assoc, Matrix.mul_assoc _ Uᴴ U, hu, Matrix.mul_one]
  rw [trace_mul_cycle]
  simp only [← Matrix.mul_assoc, hu, Matrix.one_mul]

variable {τ : Type} {X Y : τ → Sq (Fin 2)}

theorem indexDegree_triple_unitary (i j : τ) (hne : ¬ Commute (X i) (X j))
    (hx : ∀ k, State (X k)) (hy : ∀ k, State (Y k)) (h : IndexDegreePairwise X Y)
    (ht : ∀ k, (X i * X j * X k).trace = (Y i * Y j * Y k).trace) :
    ∃ U : Sq (Fin 2), Uᴴ * U = 1 ∧ U * Uᴴ = 1 ∧ ∀ k, X k = U * Y k * Uᴴ := by
  have hij : X i ≠ X j := fun e => hne (by rw [e])
  obtain ⟨U,hu,hv,hi,hj⟩ := (h i j).2 hij
  refine ⟨U,hu,hv,fun k => ?_⟩
  have hz : (U * Y k * Uᴴ).IsHermitian := by
    rw [IsHermitian, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose,
      (hy k).1.1.eq, Matrix.mul_assoc]
  have hp (a : τ) (ea : X a = U * Y a * Uᴴ) :
      (X a * (X k - U * Y k * Uᴴ)).trace = 0 := by
    rw [Matrix.mul_sub, trace_sub, indexDegree_pair_trace i j hij h, ea]
    simp only [← Matrix.mul_assoc, Matrix.mul_assoc _ Uᴴ U, hu, Matrix.mul_one]
    rw [trace_mul_cycle]
    simp only [← Matrix.mul_assoc, hu, Matrix.one_mul, sub_self]
  apply sub_eq_zero.mp
  refine indexDegree_triple_zero hne ((hx k).1.1.sub hz) ?_ (hp i hi) (hp j hj) ?_
  · rw [trace_sub,trace_mul_cycle,hu,Matrix.one_mul,(hx k).2,(hy k).2,sub_self]
  · rw [Matrix.mul_sub, trace_sub, ht, hi, hj, indexDegree_unitary_triple hu, sub_self]

theorem indexDegree_triple_exact (i j : τ) (hne : ¬ Commute (X i) (X j))
    (hx : ∀ k, State (X k)) (hy : ∀ k, State (Y k)) (f : Exact X Y) (g : Exact Y X) :
    ∀ a b c, (X a * X b * X c).trace = (Y a * Y b * Y c).trace := by
  obtain ⟨T,hT⟩ := f
  obtain ⟨R,hR⟩ := g
  have e : Exact (binaryRows (X i) (X j)) (binaryRows (Y i) (Y j)) := by
    refine ⟨T, fun k => ?_⟩
    fin_cases k
    · exact hT i
    · exact hT j
  have e' : Exact (binaryRows (Y i) (Y j)) (binaryRows (X i) (X j)) := by
    refine ⟨R, fun k => ?_⟩
    fin_cases k
    · exact hR i
    · exact hR j
  obtain ⟨U,hu,_,_,_,_,hr⟩ :=
    indexDegree_exact_unique (hx i) (hx j) (hy i) (hy j) hne e e'
  have he (k : τ) : X k = U * Y k * Uᴴ := (hR k).symm.trans (hr R (hR i) (hR j) (Y k))
  intro a b c
  rw [he,he b,he c,indexDegree_unitary_triple hu]

end QuantumCommon
