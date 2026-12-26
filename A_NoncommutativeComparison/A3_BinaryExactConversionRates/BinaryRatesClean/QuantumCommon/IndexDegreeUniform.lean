import QuantumCommon.IndexDegreeOrientation

/-! In the commuting case a nonconstant anchor determines all rows without transposition. -/
noncomputable section
namespace QuantumCommon
open Matrix QCert
open scoped ComplexOrder
variable {τ : Type} {X Y : τ → Sq (Fin 2)}

private theorem indexDegree_change_basis {A B U : Sq (Fin 2)} (hu : Uᴴ * U = 1)
    (h : Commute A B) : Commute (U * A * Uᴴ) (U * B * Uᴴ) := by
  show U * A * Uᴴ * (U * B * Uᴴ) = U * B * Uᴴ * (U * A * Uᴴ)
  simp only [← Matrix.mul_assoc, Matrix.mul_assoc _ Uᴴ U, hu, Matrix.mul_one]
  rw [Matrix.mul_assoc U A B, Matrix.mul_assoc U B A, h.eq]

theorem indexDegree_pair_commute (h : IndexDegreePairwise X Y) (i j : τ)
    (hc : Commute (X i) (X j)) : Commute (Y i) (Y j) := by
  by_cases e : X i = X j
  · rw [(h i j).1.mp e]
  obtain ⟨U,hu,hv,hi,hj⟩ := (h i j).2 e
  have ht := indexDegree_change_basis (U := Uᴴ) (by rw [conjTranspose_conjTranspose,hv]) hc
  simpa only [hi,hj,conjTranspose_conjTranspose,← Matrix.mul_assoc,
    Matrix.mul_assoc _ Uᴴ U,hu,Matrix.one_mul,Matrix.mul_one] using ht

private theorem indexDegree_commuting_zero {A B : Sq (Fin 2)} (ha : A.trace = 0)
    (hb : B.trace = 0) (hh : A.IsHermitian) (hn : A ≠ 0)
    (hc : Commute A B) (he : (A * B).trace = 0) : B = 0 := by
  have h := indexDegree_anticommute hb A
  rw [ha,he,zero_smul,zero_smul,zero_add,hc.eq] at h
  have hz : B * A = 0 := by
    rw [← two_smul ℂ (B * A)] at h
    exact (smul_eq_zero.mp h).resolve_left two_ne_zero
  obtain ⟨c,hc',hs⟩ := indexDegree_traceless_square ha hh hn
  have hf := congrArg (fun M : Sq (Fin 2) => M * A) hz
  simp only [Matrix.mul_assoc,hs,Matrix.mul_smul,Matrix.mul_one,Matrix.zero_mul] at hf
  exact (smul_eq_zero.mp hf).resolve_left (Complex.ofReal_ne_zero.mpr hc'.ne')

theorem indexDegree_pair_commuting (i j : τ) (hne : X i ≠ X j)
    (hx : ∀ k, State (X k)) (hy : ∀ k, State (Y k)) (h : IndexDegreePairwise X Y)
    (hc : ∀ k l, Commute (X k) (X l)) :
    ∃ U : Sq (Fin 2), Uᴴ * U = 1 ∧ U * Uᴴ = 1 ∧ ∀ k, X k = U * Y k * Uᴴ := by
  obtain ⟨U,hu,hv,hi,hj⟩ := (h i j).2 hne
  let Z := fun k => U * Y k * Uᴴ
  have hm (k l : τ) : Commute (Z k) (Z l) :=
    indexDegree_change_basis hu (indexDegree_pair_commute h k l (hc k l))
  have hp (k l : τ) : (X k * X l).trace = (Z k * Z l).trace := by
    rw [indexDegree_pair_trace i j hne h]
    unfold Z
    simp only [← Matrix.mul_assoc, Matrix.mul_assoc _ Uᴴ U, hu, Matrix.mul_one]
    rw [trace_mul_cycle]
    simp only [← Matrix.mul_assoc, hu, Matrix.one_mul]
  refine ⟨U,hu,hv,fun k => ?_⟩
  change X k = Z k
  apply sub_eq_zero.mp
  apply indexDegree_commuting_zero (A := X i - X j) _ _ ((hx i).1.1.sub (hx j).1.1)
    (sub_ne_zero.mpr hne)
  · exact ((hc i k).sub_left (hc j k)).sub_right
      (by rw [hi,hj]; exact (hm i k).sub_left (hm j k))
  · have ha (a : τ) (he : X a = Z a) : (X a * (X k - Z k)).trace = 0 := by
      rw [Matrix.mul_sub,trace_sub,hp,he,sub_self]
    rw [Matrix.sub_mul, trace_sub, ha i hi, ha j hj, sub_zero]
  · rw [trace_sub, (hx i).2, (hx j).2, sub_self]
  · unfold Z
    rw [trace_sub, trace_mul_cycle, hu, Matrix.one_mul, (hy k).2, (hx k).2, sub_self]

/-- A single basis change, with at most one global transpose, replaces all pairwise
basis changes as soon as the family has two different rows. -/
theorem indexDegree_pair_global (i j : τ) (hne : X i ≠ X j)
    (hx : ∀ k, State (X k)) (hy : ∀ k, State (Y k)) (h : IndexDegreePairwise X Y) :
    ∃ V : Sq (Fin 2), Vᴴ * V = 1 ∧ V * Vᴴ = 1 ∧
      ((∀ k, X k = V * Y k * Vᴴ) ∨ (∀ k, X k = V * (Y k)ᵀ * Vᴴ)) := by
  by_cases hc : ∀ k l, Commute (X k) (X l)
  · obtain ⟨U,hu,hv,he⟩ := indexDegree_pair_commuting i j hne hx hy h hc
    exact ⟨U,hu,hv,Or.inl he⟩
  push Not at hc
  obtain ⟨k,l,hkl⟩ := hc
  exact indexDegree_pair_orientation k l hkl hx hy h

end QuantumCommon
