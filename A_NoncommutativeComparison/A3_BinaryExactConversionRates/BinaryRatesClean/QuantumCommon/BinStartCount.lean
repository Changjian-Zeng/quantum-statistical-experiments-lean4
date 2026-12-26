import QuantumCommon.BinStartSupply

/-! Sharp source lengths for the protocol which first extracts a binary flag. -/
noncomputable section
namespace QuantumCommon
open Matrix QCert BlockDiagMemory
open scoped ComplexOrder
set_option maxHeartbeats 1000000

def binStartCount (N : ℕ) (q : ℝ) : ℕ :=
  if N = 0 then 0 else if q = 0 then 1 else
    ⌈(Real.log (binNorm N) + N * Real.log (3/2)) / (-Real.log q)⌉₊

theorem binStart_positive (N : ℕ) (hN : 0 < N) :
    1 < binNorm N * (3/2)^N := by
  have h : 1 ≤ binNorm N := by
    rw [binNorm_formula]
    have hi := inv_le_one_of_one_le₀ (one_le_pow₀ (show (1:ℝ) ≤ 2 by norm_num) (n := N))
    linarith
  have ht := one_lt_pow₀ (show (1:ℝ) < 3/2 by norm_num) hN.ne'
  exact ht.trans_le (le_mul_of_one_le_left (by positivity) h)

theorem binStart_count (N p : ℕ) {q : ℝ} (hq : 0 ≤ q) (hu : q < 1) :
    q^p ≤ 1 / (binNorm N * (3/2)^N) ↔ binStartCount N q ≤ p := by
  by_cases hN : N = 0
  · subst N
    norm_num [binNorm_formula,binStartCount]
    exact pow_le_one₀ hq hu.le
  rw [binStartCount,ite_eq_right hN]
  have hd := binStart_positive N (Nat.pos_of_ne_zero hN)
  have hd' := zero_lt_one.trans hd
  rcases hq.eq_or_lt with he | he
  · subst q
    rw [ite_eq_left rfl]
    cases p with
    | zero =>
      have hlt : 1 / (binNorm N * (3/2)^N) < 1 := (div_lt_one hd').mpr hd
      rw [pow_zero]
      exact iff_of_false hlt.not_ge (by decide)
    | succ p =>
      rw [zero_pow (Nat.succ_ne_zero _)]
      exact iff_of_true (by positivity) (by omega)
  rw [ite_eq_right he.ne', Nat.ceil_le, div_le_iff₀ (neg_pos.mpr (Real.log_neg he hu))]
  rw [← Real.log_le_log_iff (pow_pos he _) (by positivity), Real.log_pow, Real.log_div
    one_ne_zero hd'.ne', Real.log_one, Real.log_mul (binNorm_pos N).ne' (by positivity),
    Real.log_pow]
  constructor <;> intro h <;> linarith only [h]

theorem binStart_count_iff (N p : ℕ) {q : ℝ} (hq : 0 ≤ q) (hu : q < 1) :
    Exact (flagSingle (1-q^p)) ![realDiag (binAux N), vecProj (binAnchor N)] ↔
      binStartCount N q ≤ p :=
  (binStart_flag_iff N (pow_nonneg hq p) (pow_le_one₀ hq hu.le)).trans
    (binStart_count N p hq hu)

theorem binStart_words_iff (N p : ℕ) {q : ℝ} (hq : 0 ≤ q) (hu : q < 1) :
    Exact (flagWords (1-q) p) ![realDiag (binAux N), vecProj (binAnchor N)] ↔
      binStartCount N q ≤ p := by
  have hf := flag_words_equiv (1-q) (sub_nonneg.mpr hu.le) (sub_le_self _ hq) p
  rw [sub_sub_cancel] at hf
  rw [← binStart_count_iff N p hq hu]
  exact ⟨fun h => exact_trans hf.2 h, fun h => exact_trans hf.1 h⟩

theorem binStart_inactive (N p : ℕ) :
    Exact (flagWords 0 p) ![realDiag (binAux N), vecProj (binAnchor N)] ↔ N = 0 := by
  have hf := flag_words_equiv 0 le_rfl zero_le_one p
  simp only [sub_zero,one_pow] at hf
  have he := binStart_flag_iff N zero_le_one (le_refl 1)
  constructor
  · intro h
    have hle := he.mp (exact_trans hf.2 h)
    by_contra hn
    have hd := binStart_positive N (Nat.pos_of_ne_zero hn)
    exact hle.not_gt ((div_lt_one (zero_lt_one.trans hd)).mpr hd)
  · intro h
    apply exact_trans hf.1
    apply he.mpr
    norm_num [h,binNorm_formula]

theorem binStart_min {I : Type} [Fintype I] [DecidableEq I] {X Z E : Sq I} {q : ℝ}
    (N : ℕ) (hx : IsQuantumState X) (hz : IsQuantumState Z)
    (he : BinaryEffect E) (heZ : (E*Z).trace = 0) (heX : (E*X).trace = ((1-q:ℝ):ℂ))
    (hq : 0 ≤ q) (hu : q < 1) :
    Exact (fun i : Fin 2 => tensorPowerMat (![X,Z] i) (binStartCount N q))
      ![realDiag (binAux N), vecProj (binAnchor N)] :=
  binStart N _ hx hz he heZ heX hq hu.le ((binStart_count N _ hq hu).mpr le_rfl)

end QuantumCommon
