import QuantumCommon.CenterRestriction

/-! A pure catalyst whose nonzero pairwise products are exactly the edges
and loops of a path. The end labels use only one coordinate, including
the case d = 1 where both labels coincide as states. -/
namespace QuantumCommon
open Matrix CatalystCenterPetz
open scoped ComplexOrder

theorem path_family {d : ℕ} (hd : 0 < d) :
    ∃ K : Experiment (d+1) d, IsValidExperiment K ∧ (∀ i, (K i).rank = 1) ∧
      ∀ i j : Fin (d+1), K i * K j ≠ 0 ↔ i.val ≤ j.val+1 ∧ j.val ≤ i.val+1 := by
  let v (i : Fin (d+1)) (k : Fin d) : ℂ :=
    if k.val ≤ i.val ∧ i.val ≤ k.val + 1 then 1 else 0
  let V (i : Fin (d+1)) := BlockDiagMemory.vecProj (v i)
  have nonneg (i : Fin (d+1)) (k l : Fin d) : 0 ≤ V i k l := by
    simp only [V,BlockDiagMemory.vecProj_apply,v]
    split_ifs <;> simp
  have meet (i j : Fin (d+1)) (h : i.val ≤ j.val+1 ∧ j.val ≤ i.val+1) :
      ∃ k, v i k = 1 ∧ v j k = 1 := by
    let k : Fin d := ⟨min (min i.val j.val) (d-1),by omega⟩
    exact ⟨k,ite_eq_left (by dsimp [k]; omega),ite_eq_left (by dsimp [k]; omega)⟩
  have tr (i : Fin (d+1)) : 0 < (V i).trace := by
    obtain ⟨k,hk,_⟩ := meet i i (by omega)
    unfold Matrix.trace
    apply Finset.sum_pos' (fun l _ => nonneg i l l)
    refine ⟨k,Finset.mem_univ _,?_⟩
    change 0 < V i k k
    simp [V,BlockDiagMemory.vecProj_apply,hk]
  let K : Experiment (d+1) d := fun i => (V i).trace⁻¹ • V i
  have valid (i : Fin (d+1)) : BlockDiagMemory.IsQuantumState (K i) := by
    refine ⟨(BlockDiagMemory.vecProj_posSemidef _).smul (inv_nonneg.mpr (tr i).le),?_⟩
    unfold K
    rw [Matrix.trace_smul,smul_eq_mul,inv_mul_cancel₀ (tr i).ne']
  refine ⟨K,(center_valid_iff _).mpr valid,?_,?_⟩
  · intro i
    have hle : (K i).rank ≤ 1 := by
      unfold K V BlockDiagMemory.vecProj
      rw [← Matrix.smul_vecMulVec]
      exact Matrix.rank_vecMulVec_le _ _
    have hne : (K i).rank ≠ 0 := by
      intro he
      obtain ⟨x,hx,hx'⟩ := state_range_nonzero (valid i)
      have hb : LinearMap.range (K i).mulVecLin = ⊥ := Submodule.finrank_eq_zero.mp he
      rw [hb,Submodule.mem_bot] at hx
      exact hx' hx
    omega
  · intro i j
    have he : K i * K j = (V i).trace⁻¹ • ((V j).trace⁻¹ • (V i * V j)) := by
      unfold K
      rw [Matrix.smul_mul,Matrix.mul_smul]
    rw [he]
    constructor
    · intro hn
      by_contra h
      have hz : V i * V j = 0 := by
        ext k l
        rw [Matrix.mul_apply,Matrix.zero_apply]
        apply Finset.sum_eq_zero
        intro t _
        by_cases ha : t.val ≤ i.val ∧ i.val ≤ t.val+1
        · have hb : ¬ (t.val ≤ j.val ∧ j.val ≤ t.val+1) := by omega
          simp [V,BlockDiagMemory.vecProj_apply,v,hb]
        · simp [V,BlockDiagMemory.vecProj_apply,v,ha]
      exact hn (by rw [hz,smul_zero,smul_zero])
    · intro h
      obtain ⟨k,hk,hl⟩ := meet i j h
      apply smul_ne_zero (inv_ne_zero (tr i).ne')
      apply smul_ne_zero (inv_ne_zero (tr j).ne')
      have hp : 0 < (V i * V j) k k := by
        rw [Matrix.mul_apply]
        apply Finset.sum_pos' (fun l _ => mul_nonneg (nonneg i k l) (nonneg j l k))
        refine ⟨k,Finset.mem_univ _,?_⟩
        simp [V,BlockDiagMemory.vecProj_apply,hk,hl]
      intro hz
      rw [hz,Matrix.zero_apply] at hp
      exact lt_irrefl _ hp

end QuantumCommon
