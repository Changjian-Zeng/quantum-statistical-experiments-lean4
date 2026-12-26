import QuantumCommon.AltQuadSpeed

/-! Bounds for all tensor powers up to a common block length. -/
noncomputable section
namespace QuantumCommon
open Matrix QCert BlockDiagMemory Real
open scoped ComplexOrder
set_option maxHeartbeats 600000

variable {I G : Type} [Fintype I] [DecidableEq I] [Fintype G] [DecidableEq G]
    {X : Fin 2 → Sq I} {Y : Fin 2 → Sq G}

/-- No nesting of the finite grids is required. The width constant only depends on the
    original pair of experiments. -/
theorem altQuadSpeed_power (hx : ∀ i, IsQuantumState (X i)) (hy : ∀ i, IsQuantumState (Y i)) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ l n m : ℕ, n ≤ l → m ≤ l →
      ∀ (u : WinFace (fun i => tensorPowerMat (X i) n))
        (v : WinFace (fun i => tensorPowerMat (Y i) m)) (N : ℕ), 2 ≤ N →
        0 ≤ log (altOpt u v) - log (altCut u v (winNetNat N)) ∧
        log (altOpt u v) - log (altCut u v (winNetNat N)) ≤ 32 * exp 1 * (L*l)^2 / N := by
  obtain ⟨L,hL,hf⟩ := altWidth hx hy
  refine ⟨L,hL,fun l n m hn hm u v N hN => ?_⟩
  obtain ⟨W,hW,hW',hw⟩ := hf l n m hn hm u v
  have hX := fun i => tensorPowerMat_isQuantumState (hx i) n
  have hY := fun i => tensorPowerMat_isQuantumState (hy i) m
  obtain ⟨hl,hu⟩ := altCut_lower hX hY u v (winNetNat_good hN)
  refine ⟨sub_nonneg.mpr (log_le_log (zero_lt_one.trans_le hl) hu),?_⟩
  exact (altQuadSpeed_width hX hY u v hW hw hN).trans
    (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hW hW' 2) (by positivity))
      (Nat.cast_nonneg _))

/-- A strictly positive logarithmic distance to the threshold gives an
    upper bound on the denominator needed to certify failure. -/
theorem altQuadSpeed_detect (hx : ∀ i, IsQuantumState (X i)) (hy : ∀ i, IsQuantumState (Y i))
    (u : WinFace X) (v : WinFace Y) {c D : ℝ} (hc : 1 ≤ c) {N : ℕ} (hN : 2 ≤ N)
    (he : log (altOpt u v) - log (altCut u v (winNetNat N)) ≤ D / (N:ℝ))
    (hd : D < (N:ℝ) * (log (altOpt u v) - log c)) : AltFails u v c (winNetNat N) := by
  have hp : (0:ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  rw [mul_comm (N:ℝ)] at hd
  have hg := he.trans_lt ((div_lt_iff₀ hp).mpr hd)
  obtain ⟨hl,_,h⟩ := altCut_spec hx hy u v (winNetNat_good hN)
  apply (altFails_iff (hx 0).1 (hy 0).1 u v c (winNetNat N)).mpr
  intro C hC
  have hb := log_le_log (zero_lt_one.trans_le hl) ((h c hc).2.mp ⟨C,hC⟩)
  linarith only [hb,hg]

theorem altQuadSpeed_obstruction (hx : ∀ i, IsQuantumState (X i))
    (hy : ∀ i, IsQuantumState (Y i)) (u : WinFace X) (v : WinFace Y) :
    ∃ D : ℝ, 0 < D ∧ ∀ c : ℝ, 1 ≤ c → c < altOpt u v →
      ∀ N : ℕ, 2 ≤ N → D / (log (altOpt u v) - log c) < (N:ℝ) →
        AltFails u v c (winNetNat N) := by
  obtain ⟨D,hD,h⟩ := altQuadSpeed hx hy u v
  refine ⟨D,hD,fun c hc hc' N hN hn => ?_⟩
  exact altQuadSpeed_detect hx hy u v hc hN (h _ hN)
    ((div_lt_iff₀ (sub_pos.mpr (log_lt_log (zero_lt_one.trans_le hc) hc'))).mp hn)

end QuantumCommon
