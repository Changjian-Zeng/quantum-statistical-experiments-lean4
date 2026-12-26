import QuantumCommon.IndexDegreeReflect

/-! Pairwise agreement of two-dimensional families allows one global reversal of orientation. -/
noncomputable section
namespace QuantumCommon
open Matrix QCert
open scoped ComplexOrder
variable {τ : Type} {X Y : τ → Sq (Fin 2)}

def IndexDegreePairwise (X Y : τ → Sq (Fin 2)) : Prop :=
  ∀ i j, (X i = X j ↔ Y i = Y j) ∧
    (X i ≠ X j → ∃ U : Sq (Fin 2), Uᴴ * U = 1 ∧ U * Uᴴ = 1 ∧
      X i = U * Y i * Uᴴ ∧ X j = U * Y j * Uᴴ)

private theorem indexDegree_conjugate_trace {U : Sq (Fin 2)} (hu : Uᴴ * U = 1)
    (A B : Sq (Fin 2)) :
    (U * A * Uᴴ * (U * B * Uᴴ)).trace = (A * B).trace := by
  simp only [← Matrix.mul_assoc, Matrix.mul_assoc _ Uᴴ U, hu, Matrix.mul_one]
  rw [trace_mul_cycle]
  simp only [← Matrix.mul_assoc, hu, Matrix.one_mul]

/-- Pairwise witnesses may be chosen separately, including for the two diagonal terms. -/
theorem indexDegree_pair_trace (i j : τ) (hne : X i ≠ X j) (h : IndexDegreePairwise X Y)
    (k l : τ) : (X k * X l).trace = (Y k * Y l).trace := by
  by_cases hk : X k = X l
  · rw [← hk, ← (h k l).1.mp hk]
    have he : ∃ t, X k ≠ X t := by
      by_cases e : X k = X i
      · exact ⟨j, e ▸ hne⟩
      · exact ⟨i,e⟩
    obtain ⟨t,ht⟩ := he
    obtain ⟨U,hu,_,hu',_⟩ := (h k t).2 ht
    rw [hu',indexDegree_conjugate_trace hu]
  · obtain ⟨U,hu,_,he,hf⟩ := (h k l).2 hk
    rw [he,hf,indexDegree_conjugate_trace hu]

private theorem indexDegree_aligned (i j : τ) (hne : ¬ Commute (X i) (X j))
    (hx : ∀ k, (X k).IsHermitian) (hy : ∀ k, (Y k).IsHermitian)
    (ht : ∀ k, (X k).trace = (Y k).trace)
    (hp : ∀ k l, (X k * X l).trace = (Y k * Y l).trace)
    (hi : X i = Y i) (hj : X j = Y j) :
    X = Y ∨ ∃ W : Sq (Fin 2), Wᴴ * W = 1 ∧ W * Wᴴ = 1 ∧
      ∀ k, X k = W * (Y k)ᵀ * Wᴴ := by
  by_cases h : X = Y
  · exact Or.inl h
  obtain ⟨t,ht'⟩ := Function.ne_iff.mp h
  have hz (k : τ) : (X k - Y k).trace = 0 := by rw [trace_sub,ht,sub_self]
  have ho (a : τ) (ha : X a = Y a) (k : τ) : (X a * (X k - Y k)).trace = 0 := by
    rw [Matrix.mul_sub, trace_sub, hp, ha, sub_self]
  have hh := (hx t).sub (hy t)
  obtain ⟨c,hc,he⟩ := indexDegree_traceless_square (hz t) hh (sub_ne_zero.mpr ht')
  let W := ((Real.sqrt c : ℂ)⁻¹) • ((X t - Y t) * indexDegree_skew)
  have hw : W * Wᴴ = 1 := indexDegree_reflect_unitary hh hc he
  refine Or.inr ⟨W,mul_eq_one_comm.mp hw,hw,fun k => ?_⟩
  obtain ⟨d,hd⟩ := indexDegree_normal_product hne (hz t) (hz k)
    (ho i hi t) (ho j hj t) (ho i hi k) (ho j hj k)
  have hf := indexDegree_reflect (Complex.ofReal_ne_zero.mpr hc.ne') (hz t) he hd
    (hp t t) (hp k t) (ht k)
  have hW : X k * W = W * (Y k)ᵀ := by
    unfold W
    rw [Matrix.mul_smul, Matrix.smul_mul, hf]
  rw [← hW, Matrix.mul_assoc, hw, Matrix.mul_one]

/-- A noncommuting anchor suffices. The pairwise trace data leave at most one
choice of orientation after the anchor has been aligned. -/
theorem indexDegree_pair_orientation (i j : τ) (hne : ¬ Commute (X i) (X j))
    (hx : ∀ k, State (X k)) (hy : ∀ k, State (Y k)) (h : IndexDegreePairwise X Y) :
    ∃ V : Sq (Fin 2), Vᴴ * V = 1 ∧ V * Vᴴ = 1 ∧
      ((∀ k, X k = V * Y k * Vᴴ) ∨ (∀ k, X k = V * (Y k)ᵀ * Vᴴ)) := by
  have hij : X i ≠ X j := fun e => hne (by rw [e])
  obtain ⟨U,hu,hv,hi,hj⟩ := (h i j).2 hij
  let Z := fun k => U * Y k * Uᴴ
  have hz (k : τ) : (Z k).IsHermitian := by
    unfold Z
    rw [IsHermitian, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose,
      (hy k).1.1.eq, Matrix.mul_assoc]
  have ht (k : τ) : (X k).trace = (Z k).trace := by
    unfold Z
    rw [trace_mul_cycle, hu, Matrix.one_mul, (hx k).2, (hy k).2]
  have hp (k l : τ) : (X k * X l).trace = (Z k * Z l).trace :=
    (indexDegree_pair_trace i j hij h k l).trans (indexDegree_conjugate_trace hu _ _).symm
  rcases indexDegree_aligned i j hne (fun k => (hx k).1.1) hz ht hp hi hj with e|⟨W,_,hw,he⟩
  · exact ⟨U,hu,hv,Or.inl (fun k => congrFun e k)⟩
  · let V := W * Uᴴᵀ
    have ht' : (Uᴴᵀ)ᴴ = Uᵀ := by
      rw [conjTranspose_transpose_eq_transpose_conjTranspose, conjTranspose_conjTranspose]
    have hV : V * Vᴴ = 1 := by
      unfold V
      rw [conjTranspose_mul,ht',← Matrix.mul_assoc,Matrix.mul_assoc W,← transpose_mul,
        hv,transpose_one,Matrix.mul_one,hw]
    refine ⟨V,mul_eq_one_comm.mp hV,hV,Or.inr (fun k => ?_)⟩
    rw [he]
    unfold V Z
    rw [conjTranspose_mul,ht',transpose_mul,transpose_mul]
    simp only [Matrix.mul_assoc]

end QuantumCommon
