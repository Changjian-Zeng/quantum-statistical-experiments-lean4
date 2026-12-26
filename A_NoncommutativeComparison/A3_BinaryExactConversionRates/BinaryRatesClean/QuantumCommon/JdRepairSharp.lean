import QuantumCommon.JdRepairCore

noncomputable section
namespace QuantumCommon
open Matrix QCert BlockDiagMemory Real
open scoped ComplexOrder Kronecker
set_option maxHeartbeats 1800000

variable {I G U : Type} [Fintype I] [DecidableEq I] [Fintype G] [DecidableEq G]
  [Fintype U] [DecidableEq U] {Z : Fin 2 → Sq I} {Y S : Fin 2 → Sq G}
  {R : Fin 2 → Sq U} {p : Fin 2 → ℝ}

/-- Preserve the specified channel on the entire unmarked sector, including
    inputs that are never encountered by the given experiment. -/
theorem jdRepair_fixed (T : CPTPMap I G) (hz : ∀ i, IsQuantumState (Z i))
    (hy : ∀ i, IsQuantumState (Y i)) (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1) :
    (∃ V : CPTPMap (I ⊕ Fin 2) G,
      (∀ (A : Fin 2 → Sq I) i, V.apply (fcRows A (fun _ => 1) i) = T.apply (A i)) ∧
      ∀ i, V.apply (fcRows Z p i) = Y i) ↔
    ∀ i, LoewnerLE ((p i:ℂ) • T.apply (Z i)) (Y i) := by
  constructor
  · rintro ⟨V,hV,h⟩ i
    obtain ⟨T',D,hD,h'⟩ := fcRows_restrict_all V
    have ht : T'.apply (Z i) = T.apply (Z i) := by
      simpa only [h',sub_self,Complex.ofReal_zero,Complex.ofReal_one,zero_smul,
        one_smul,add_zero] using hV Z i
    unfold LoewnerLE
    rw [← h i,h',ht,add_sub_cancel_left]
    exact (hD i).1.smul (show (0:ℂ) ≤ ((1-p i:ℝ):ℂ) by exact_mod_cast sub_nonneg.mpr (hp i).2)
  · intro hd
    obtain ⟨V,_,_,hV,h⟩ := fcRows_residual hz hy (fun i => (hp i).1) (fun i => (hp i).2)
      (r := fun _ => 1) (fun _ => zero_le_one) (fun _ => le_rfl) T
      (by simpa only [one_mul] using hd)
    refine ⟨V,fun A i => by simp [hV],fun i => ?_⟩
    symm
    simpa only [Complex.ofReal_one,one_smul,sub_self,Complex.ofReal_zero,
      zero_smul,sub_eq_zero] using h i

/-- A sharp criterion for the prescribed repair. Failure has precisely the
    original mass times the miss probability. Neither branch needs division. -/
theorem jdRepair_sharp (T : CPTPMap I (G ⊕ U)) (hz : ∀ i, IsQuantumState (Z i))
    (hy : ∀ i, IsQuantumState (Y i)) (hr : ∀ i, IsQuantumState (R i))
    (hT : ∀ i, T.apply (Z i) =
      fromBlocks (S i) 0 0 (((1-(S i).trace.re : ℝ) : ℂ) • R i))
    (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1) :
    let q := fun i => 1-p i+p i*(S i).trace.re
    (∃ V : CPTPMap (I ⊕ Fin 2) (G ⊕ U),
      (∀ (A : Fin 2 → Sq I) i, V.apply (fcRows A (fun _ => 1) i) = T.apply (A i)) ∧
      ∀ i, V.apply (fcRows Z p i) =
        fromBlocks ((q i : ℂ) • Y i) 0 0 (((1-q i : ℝ) : ℂ) • R i)) ↔
    ∀ i, LoewnerLE ((p i : ℂ) • S i) ((q i : ℂ) • Y i) := by
  intro q
  have hq (i) : 0 ≤ q i ∧ q i ≤ 1 := by
    have ht := T.apply_posSemidef (hz i).1
    rw [hT] at ht
    obtain ⟨ha,hb⟩ := jdRepair_trace (hr i) ht
    exact ⟨add_nonneg (sub_nonneg.mpr (hp i).2) (mul_nonneg (hp i).1 ha),
      by unfold q; linarith [mul_le_of_le_one_right (hp i).1 hb]⟩
  rw [jdRepair_fixed T hz (fun i => jdRepair_state (hy i) (hr i) (hq i)) hp]
  apply forall_congr'
  intro i
  rw [hT]
  have hf : 1-q i = p i * (1-(S i).trace.re) := by unfold q; ring
  have he : (p i:ℂ) • blk (S i) (((1-(S i).trace.re : ℝ) : ℂ) • R i) =
      blk ((p i:ℂ) • S i) (((1-q i:ℝ):ℂ) • R i) := by
    rw [hf, Complex.ofReal_mul, ← smul_smul]
    ext (k|k) (l|l) <;> simp [blk]
  change (blk _ _ - (p i:ℂ) • blk (S i) _).PosSemidef ↔ _
  rw [he,blk_sub,sub_self]
  exact ⟨fun h => h.submatrix Sum.inl,fun h => blk_posSemidef h PosSemidef.zero⟩

end QuantumCommon
