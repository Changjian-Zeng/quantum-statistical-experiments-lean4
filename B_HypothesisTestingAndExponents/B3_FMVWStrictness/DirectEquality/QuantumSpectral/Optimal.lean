import QuantumSpectral.Pieces

noncomputable section
namespace QuantumSpectral
open Matrix
open scoped MatrixOrder ComplexOrder

variable {ι : Type} [Fintype ι] [DecidableEq ι]

private theorem proj_eff {T : Mat ι} (h : Proj T) : Eff T := by
  constructor
  · have k := Matrix.posSemidef_conjTranspose_mul_self T
    rwa [h.1, h.2] at k
  · have k := Matrix.posSemidef_conjTranspose_mul_self (1-T)
    rwa [conjTranspose_sub, conjTranspose_one, h.1, Matrix.sub_mul,
      Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one, h.2, sub_self, sub_zero] at k

omit [DecidableEq ι] in
private theorem select_sign (a : ι → ℝ) (P : ι → Mat ι)
    (hp : ∀ i, Proj (P i)) (op : ∀ i j, i ≠ j → P i * P j = 0) :
    ∃ T : Mat ι, Proj T ∧ ∀ i, P i * T = if 0 ≤ a i then P i else 0 := by
  let s := Finset.univ.filter fun i => 0 ≤ a i
  let T := ∑ i ∈ s, P i
  have hit (i) : P i * T = if 0 ≤ a i then P i else 0 := by
    unfold T
    rw [Finset.mul_sum]
    by_cases hi : 0 ≤ a i
    · rw [Finset.sum_eq_single_of_mem i (by simp [s, hi])]
      · simp [hi,(hp i).2]
      · intro j _ h; exact op i j (Ne.symm h)
    · simp only [hi, ite_false]
      exact Finset.sum_eq_zero fun j hj => op i j (by
        rintro rfl; exact hi (Finset.mem_filter.mp hj).2)
  refine ⟨T,⟨?_,?_⟩,hit⟩
  · unfold T
    rw [conjTranspose_sum]
    exact Finset.sum_congr rfl fun i _ => (hp i).1
  · calc T*T = ∑ i ∈ s, P i * T := Finset.sum_mul s P T
         _ = T := Finset.sum_congr rfl fun i hi => by
           rw [hit]; simp [(Finset.mem_filter.mp hi).2]

private theorem risk_eq (A B T : Mat ι) :
    risk A B T = A.trace.re - ((A-B)*T).trace.re := by
  simp only [risk, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, trace_sub, Complex.sub_re]
  ring

theorem optimum (A B : Mat ι) (ha : A.IsHermitian) (hb : B.IsHermitian) :
    ∃ T : Mat ι, Proj T ∧ Eff T ∧ ∀ S, Eff S → risk A B T ≤ risk A B S := by
  obtain ⟨P,hp,op,e⟩ := hermitian_pieces (ha.sub hb)
  let a := (ha.sub hb).eigenvalues
  obtain ⟨T,ht,hit⟩ := select_sign a P hp op
  refine ⟨T,ht,proj_eff ht, fun S hs => ?_⟩
  rw [risk_eq, risk_eq, e, synth_trace, synth_trace]
  apply sub_le_sub_left
  apply Finset.sum_le_sum
  intro i _
  change a i * (P i * S).trace.re ≤ a i * (P i * T).trace.re
  rw [hit]
  split
  · rename_i h
    apply mul_le_mul_of_nonneg_left _ h
    have k := trace_pos (hp i) hs.2
    rwa [Matrix.mul_sub, Matrix.mul_one, trace_sub, Complex.sub_re, sub_nonneg] at k
  · rename_i h
    simp only [trace_zero, Complex.zero_re, mul_zero]
    exact mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge h) (trace_pos (hp i) hs.1)

end QuantumSpectral
