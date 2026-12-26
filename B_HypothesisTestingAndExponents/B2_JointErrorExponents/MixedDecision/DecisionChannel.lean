import HalfTrace
noncomputable section
namespace MultipleDecisions
open Matrix BlockDiagMemory
open scoped ComplexOrder MatrixOrder

variable {I H K : Type} [Fintype I] [DecidableEq I] [Fintype H] [DecidableEq H]
  [Fintype K] [DecidableEq K]

abbrev Mat (H : Type) := Matrix H H ℂ

structure Test (I H : Type) [Fintype I] [DecidableEq H] where
  op : I → Mat H
  pos : ∀ i, (op i).PosSemidef
  total : ∑ i, op i = 1

omit [Fintype H] [DecidableEq I] in
theorem Test.effect (M : Test I H) (i : I) : BinaryEffect (M.op i) := by
  refine ⟨M.pos i, Matrix.nonneg_iff_posSemidef.mp (sub_nonneg.mpr ?_)⟩
  rw [← M.total]
  exact Finset.single_le_sum (fun j _ => (M.pos j).nonneg) (Finset.mem_univ _)

omit [DecidableEq I] in
theorem pull (P : CPTPMap H K) (M : Test I K) :
    ∃ N : Test I H, ∀ (X : Mat H) i, (N.op i * X).trace = (M.op i * P.apply X).trace := by
  let E := fun i => ∑ r, (P.kraus r)ᴴ * M.op i * P.kraus r
  have h (i) : (E i).PosSemidef :=
    Matrix.posSemidef_sum _ (fun r _ => (M.pos i).conjTranspose_mul_mul_same (P.kraus r))
  have hs : ∑ i, E i = 1 := by
    unfold E
    rw [Finset.sum_comm]
    simp only [← Matrix.sum_mul, ← Matrix.mul_sum, M.total, Matrix.mul_one]
    exact P.trace_preserving
  refine ⟨⟨E,h,hs⟩, fun X i => ?_⟩
  simp only [E, Matrix.sum_mul, trace_sum, CPTPMap.apply, CPMap.apply, Matrix.mul_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  simp only [Matrix.mul_assoc]
  rw [trace_mul_comm (P.kraus r)ᴴ]
  simp only [Matrix.mul_assoc]

omit [Fintype K] in
theorem rank_single_one (i : K) (j : I) :
    (single i j (1 : ℂ) : Matrix K I ℂ).rank ≤ 1 := by
  let u := fun a => if i = a then (1 : ℂ) else 0
  let v := fun a => if j = a then (1 : ℂ) else 0
  have eq : (single i j (1 : ℂ) : Matrix K I ℂ) = vecMulVec u v := by
    ext a b
    by_cases ha : i = a <;> by_cases hb : j = b <;> simp [vecMulVec, u,v,ha,hb]
  rw [eq]
  exact rank_vecMulVec_le _ _

theorem prepare (Y : I → Mat K) (hy : ∀ i, IsQuantumState (Y i)) :
    ∃ P : CPTPMap I K, (∀ r, (P.kraus r).rank ≤ 1) ∧
      ∀ X, P.apply X = ∑ i, X i i • Y i := by
  let V := fun i => CFC.sqrt (Y i)
  have hv (i) : (V i)ᴴ = V i :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg (Y i))).isHermitian.eq
  have sq (i) : V i * V i = Y i := CFC.sqrt_mul_sqrt_self _ (hy i).1.nonneg
  let L := fun p : I × K => V p.1 * single p.2 p.1 (1 : ℂ)
  let e := Fintype.equivFin (I × K)
  have a (i : I) (j : K) : (L (i,j))ᴴ * L (i,j) = (Y i j j) • (single i i (1 : ℂ) : Mat I) := by
    simp only [L, conjTranspose_mul, conjTranspose_single, star_one, hv,
      ← Matrix.mul_assoc, Matrix.mul_assoc (single i j (1 : ℂ)) (V i), sq,
      single_mul_mul_single, one_mul, mul_one, smul_single, smul_eq_mul]
  have htp : ∑ r, (L (e.symm r))ᴴ * L (e.symm r) = 1 := by
    rw [← e.sum_comp]
    simp only [Equiv.symm_apply_apply, Fintype.sum_prod_type, a, ← Finset.sum_smul]
    have tr (i) : ∑ j, Y i j j = 1 := (hy i).2
    simp only [tr, one_smul, sum_single_one]
  refine ⟨⟨⟨_, fun r => L (e.symm r)⟩,htp⟩,fun r => ?_,fun X => ?_⟩
  · exact (rank_mul_le_right _ _).trans (rank_single_one _ _)
  change ∑ r, L (e.symm r) * X * (L (e.symm r))ᴴ = _
  rw [← e.sum_comp]
  simp only [Fintype.sum_prod_type, Equiv.symm_apply_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  have t (j : K) : L (i,j) * X * (L (i,j))ᴴ =
      V i * (X i i • (single j j (1 : ℂ) : Mat K)) * V i := by
    simp only [L, conjTranspose_mul, conjTranspose_single, star_one, hv]
    rw [← Matrix.mul_assoc, Matrix.mul_assoc (V i) _ X,
      Matrix.mul_assoc (V i) _ (single i j (1 : ℂ)), single_mul_mul_single,
      smul_single, smul_eq_mul, one_mul, mul_one]
  simp only [t, ← Matrix.sum_mul, ← Matrix.mul_sum, ← Finset.smul_sum, sum_single_one,
    Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, sq]

theorem measure_prepare (M : Test I H) (Y : I → Mat K) (hy : ∀ i, IsQuantumState (Y i)) :
    ∃ P : CPTPMap H K, (∀ r, (P.kraus r).rank ≤ 1) ∧
      ∀ X, P.apply X = ∑ i, (M.op i * X).trace • Y i := by
  obtain ⟨Q,hq⟩ := QuantumErasure.channel_of_effects M.op M.pos M.total
  obtain ⟨P,hp,ht⟩ := prepare Y hy
  refine ⟨P.comp Q, fun r => ?_, fun X => ?_⟩
  · exact (rank_mul_le_left _ _).trans (hp _)
  · rw [CPTPMap.comp_apply, hq, ht]
    simp only [diagonal_apply_eq]

end MultipleDecisions
