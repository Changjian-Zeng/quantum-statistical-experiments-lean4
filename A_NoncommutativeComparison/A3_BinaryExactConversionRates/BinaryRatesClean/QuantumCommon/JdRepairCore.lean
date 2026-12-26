import QuantumCommon.FcOneEmpty

noncomputable section
namespace QuantumCommon
open Matrix QCert BlockDiagMemory Real
open scoped ComplexOrder Kronecker
set_option maxHeartbeats 1800000

variable {I G U : Type} [Fintype I] [DecidableEq I] [Fintype G] [DecidableEq G]
  [Fintype U] [DecidableEq U] {Z : Fin 2 → Sq I} {Y S : Fin 2 → Sq G}
  {R : Fin 2 → Sq U} {p : Fin 2 → ℝ} {L : ℝ}

omit [DecidableEq G] [DecidableEq U] in
theorem jdRepair_state {A : Sq G} {B : Sq U} {q : ℝ}
    (ha : IsQuantumState A) (hb : IsQuantumState B) (hq : 0 ≤ q ∧ q ≤ 1) :
    IsQuantumState (fromBlocks ((q : ℂ) • A) 0 0 (((1-q : ℝ) : ℂ) • B)) := by
  change IsQuantumState (blk _ _)
  refine ⟨blk_posSemidef (ha.1.smul (show (0:ℂ) ≤ (q:ℂ) by exact_mod_cast hq.1))
    (hb.1.smul (show (0:ℂ) ≤ ((1-q:ℝ):ℂ) by exact_mod_cast sub_nonneg.mpr hq.2)), ?_⟩
  simp [blk_trace, trace_smul, ha.2, hb.2]

omit [DecidableEq G] [DecidableEq U] in
theorem jdRepair_trace {A : Sq G} {B : Sq U} (hb : IsQuantumState B)
    (h : (fromBlocks A 0 0 (((1-A.trace.re : ℝ) : ℂ) • B)).PosSemidef) :
    0 ≤ A.trace.re ∧ A.trace.re ≤ 1 := by
  have ha : A.PosSemidef := h.submatrix Sum.inl
  have ht : (((1-A.trace.re : ℝ) : ℂ) • B).PosSemidef := h.submatrix Sum.inr
  refine ⟨(Complex.nonneg_iff.mp ha.trace_nonneg).1, sub_nonneg.mp ?_⟩
  simpa [trace_smul, hb.2] using (Complex.nonneg_iff.mp ht.trace_nonneg).1

omit [DecidableEq G] [DecidableEq U] in
theorem jdRepair_slack {A C : Sq G} (B : Sq U) {u q : ℝ}
    (hc : C.PosSemidef) (h : LoewnerLE A ((L:ℂ) • C))
    (hu : 0 ≤ u) (hq : u * L ≤ q) (hf : 1-q = u*(1-A.trace.re)) :
    LoewnerLE ((u:ℂ) • fromBlocks A 0 0 (((1-A.trace.re : ℝ) : ℂ) • B))
      (fromBlocks ((q:ℂ) • C) 0 0 (((1-q : ℝ) : ℂ) • B)) := by
  have hs := (show ((L:ℂ) • C - A).PosSemidef from h).smul
    (show (0:ℂ) ≤ (u:ℂ) by exact_mod_cast hu)
  have hd := hc.smul (show (0:ℂ) ≤ ((q-u*L : ℝ):ℂ) by exact_mod_cast sub_nonneg.mpr hq)
  have ht : ((q:ℂ) • C - (u:ℂ) • A).PosSemidef := by
    rw [smul_sub, smul_smul] at hs
    rw [Complex.ofReal_sub, Complex.ofReal_mul, sub_smul] at hd
    simpa only [sub_add_sub_cancel] using hd.add hs
  have he : (u:ℂ) • blk A (((1-A.trace.re : ℝ) : ℂ) • B) =
      blk ((u:ℂ) • A) (((1-q:ℝ):ℂ) • B) := by
    rw [hf, Complex.ofReal_mul, ← smul_smul]
    ext (i|i) (j|j) <;> simp [blk]
  change (blk _ _ - (u:ℂ) • blk A _).PosSemidef
  rw [he, blk_sub, sub_self]
  exact blk_posSemidef ht PosSemidef.zero

/-- The row-specific success law, allowing sharp bounds from the actual trace. -/
theorem jdRepair_law (hz : ∀ i, IsQuantumState (Z i)) (hy : ∀ i, IsQuantumState (Y i))
    (hr : ∀ i, IsQuantumState (R i)) (hS : ∀ i, LoewnerLE (S i) ((L : ℂ) • Y i))
    (hg : Exact Z (fun i => fromBlocks (S i) 0 0 (((1-(S i).trace.re : ℝ) : ℂ) • R i)))
    (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1)
    (hd : ∀ i, p i * L ≤ 1-p i+p i*(S i).trace.re) :
    let q := fun i => 1-p i+p i*(S i).trace.re
    (∀ i, 0 ≤ q i ∧ q i ≤ 1) ∧
      Exact (fcRows Z p) (fun i => fromBlocks ((q i : ℂ) • Y i) 0 0
        (((1-q i : ℝ) : ℂ) • R i)) := by
  obtain ⟨T,hT⟩ := hg
  intro q
  have hq (i) : 0 ≤ q i ∧ q i ≤ 1 := by
    have ht := T.apply_posSemidef (hz i).1
    rw [hT] at ht
    obtain ⟨ha,hb⟩ := jdRepair_trace (hr i) ht
    exact ⟨add_nonneg (sub_nonneg.mpr (hp i).2) (mul_nonneg (hp i).1 ha),
      by unfold q; linarith [mul_le_of_le_one_right (hp i).1 hb]⟩
  refine ⟨hq, (fcRows_exact_iff hz (fun i => jdRepair_state (hy i) (hr i) (hq i))
    (fun i => (hp i).1) (fun i => (hp i).2)).mpr ⟨T,fun i => ?_⟩⟩
  rw [hT]
  exact jdRepair_slack (R i) (hy i).1 (hS i) (hp i).1 (hd i) (by unfold q; ring)

/-- A uniform sufficient cost, including the degenerate case of certain misses. -/
theorem jdRepair_core (hz : ∀ i, IsQuantumState (Z i)) (hy : ∀ i, IsQuantumState (Y i))
    (hr : ∀ i, IsQuantumState (R i)) (hL : 0 ≤ L)
    (hS : ∀ i, LoewnerLE (S i) ((L : ℂ) • Y i))
    (hg : Exact Z (fun i => fromBlocks (S i) 0 0 (((1-(S i).trace.re : ℝ) : ℂ) • R i)))
    (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1 / (1 + L)) :
    ∃ q : Fin 2 → ℝ, (∀ i, 0 ≤ q i ∧ q i ≤ 1) ∧
      Exact (fcRows Z p) (fun i => fromBlocks ((q i : ℂ) • Y i) 0 0
        (((1-q i : ℝ) : ℂ) • R i)) := by
  have hl : 0 < 1+L := by positivity
  have hu (i) : 0 ≤ p i ∧ p i ≤ 1 :=
    ⟨(hp i).1, (hp i).2.trans ((div_le_one hl).mpr (by linarith))⟩
  refine ⟨_, jdRepair_law hz hy hr hS hg hu (fun i => ?_)⟩
  obtain ⟨T,hT⟩ := hg
  have ht := T.apply_posSemidef (hz i).1
  rw [hT] at ht
  have hs := (jdRepair_trace (hr i) ht).1
  linarith [(le_div_iff₀ hl).mp (hp i).2, mul_nonneg (hp i).1 hs]

end QuantumCommon
