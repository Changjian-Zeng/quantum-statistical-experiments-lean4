import QuantumCommon.CenterRestriction

/-! Nonzero products concatenate through any rank-one intermediate row. -/
namespace QuantumCommon
open Matrix CatalystCenterPetz Module
open scoped ComplexOrder

theorem rank_one_product {d : ℕ} {A B C : Matrix (Fin d) (Fin d) ℂ}
    (hb : B.rank = 1) (hab : A * B ≠ 0) (hbc : B * C ≠ 0) : A * (B * C) ≠ 0 := by
  have hsub : LinearMap.range (B * C).mulVecLin ≤ LinearMap.range B.mulVecLin := by
    rintro _ ⟨v,rfl⟩
    exact ⟨C *ᵥ v,by rw [mulVecLin_apply,mulVecLin_apply,mulVec_mulVec]⟩
  have he : LinearMap.range (B * C).mulVecLin = LinearMap.range B.mulVecLin := by
    apply hsub.eq_of_not_lt
    intro hlt
    have hdim := Submodule.finrank_lt_finrank_of_lt hlt
    change finrank ℂ (LinearMap.range B.mulVecLin) = 1 at hb
    have hzero : LinearMap.range (B * C).mulVecLin = ⊥ :=
      Submodule.finrank_eq_zero.mp (by omega)
    apply hbc
    apply Matrix.ext_of_mulVec_single
    intro i
    rw [Matrix.zero_mulVec]
    have hm : (B * C) *ᵥ Pi.single i 1 ∈ LinearMap.range (B * C).mulVecLin := ⟨_,rfl⟩
    rwa [hzero,Submodule.mem_bot] at hm
  intro hz
  apply hab
  apply Matrix.ext_of_mulVec_single
  intro i
  have hm : B *ᵥ Pi.single i 1 ∈ LinearMap.range B.mulVecLin := ⟨_,rfl⟩
  rw [← he] at hm
  obtain ⟨v,hv⟩ := hm
  rw [mulVecLin_apply] at hv
  rw [← mulVec_mulVec,← hv,mulVec_mulVec,hz,zero_mulVec,zero_mulVec]

theorem coupled_step {h d : ℕ} {K : Experiment h d} {i j k : Fin h}
    (hr : (K j).rank = 1) (hc : CoupledRows K i j) (hn : K j * K k ≠ 0) :
    CoupledRows K i k := by
  obtain ⟨B,hB,h⟩ := hc
  refine ⟨B * K j,StarGen.mul hB (StarGen.gen j),?_⟩
  simpa only [Matrix.mul_assoc] using rank_one_product hr h hn

theorem path_full {d : ℕ} {K : Experiment (d+1) d} (hk : IsValidExperiment K)
    (hr : ∀ i, (K i).rank = 1)
    (ha : ∀ i j : Fin (d+1), K i * K j ≠ 0 ↔ i.val ≤ j.val+1 ∧ j.val ≤ i.val+1) :
    CoupledRows K 0 (Fin.last d) := by
  have aux (n : ℕ) (hn : n < d+1) : CoupledRows K 0 ⟨n,hn⟩ := by
    induction n with
    | zero =>
      refine ⟨1,StarGen.one,?_⟩
      rw [Matrix.mul_one]
      have h0 := (center_valid_iff K).mp hk 0
      change K 0 * K 0 ≠ 0
      intro hz
      have hz' : (K 0)ᴴ * K 0 = 0 := by rw [h0.1.isHermitian.eq,hz]
      have ht := h0.2
      rw [Matrix.conjTranspose_mul_self_eq_zero.mp hz',Matrix.trace_zero] at ht
      exact zero_ne_one ht
    | succ n ih =>
      exact coupled_step (hr ⟨n,by omega⟩) (ih (by omega))
        ((ha _ _).mpr ⟨by dsimp; omega,by simp⟩)
  exact aux d (Nat.lt_succ_self _)

end QuantumCommon
