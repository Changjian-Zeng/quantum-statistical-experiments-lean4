import QuantumCommon.CrossTarget
import QuantumCommon.SingularPairReflect

/-! If a row is always erased, the preparation of the common output is
forced. At every positive output length the remaining matrix order
reflects to one copy, including when the target is singular. -/
namespace QuantumCommon
open Matrix QCert BlockDiagMemory Real
open scoped ComplexOrder
set_option maxHeartbeats 1500000
variable {I : Type} [Fintype I] [DecidableEq I] {A B : Sq I} {x y : ℝ}

omit [Fintype I] [DecidableEq I] in
private theorem pure_word_order (A B : Sq I) (m : ℕ) (u : ℂ) :
    (tensorPowerMat B m - u • tensorPowerMat A m).PosSemidef ↔
      (tpow B m - u • tpow A m).PosSemidef := by
  let e := recursiveWord I m
  have he : tensorPowerMat B m - u • tensorPowerMat A m =
      (tpow B m - u • tpow A m).submatrix e e := by
    rw [← tpow_word,← tpow_word]
    rfl
  rw [he]
  constructor
  · intro h
    have eq (Z : Sq (IxPow I m)) : (Z.submatrix e e).submatrix e.symm e.symm = Z := by
      ext i j
      simp
    simpa only [eq] using h.submatrix e.symm
  · exact fun h => h.submatrix e

omit [DecidableEq I] in
private theorem fixed_preparation (ha : IsQuantumState A) (hb : IsQuantumState B)
    (h : (A-B).PosSemidef) : A = B := by
  apply sub_eq_zero.mp
  exact h.trace_eq_zero_iff.mp (by rw [trace_sub,ha.2,hb.2,sub_self])

theorem cross_one_left (hy : y ∈ Set.Icc (0:ℝ) 1)
    (ha : IsQuantumState A) (hb : IsQuantumState B) (n m : ℕ) :
    plainBlocks (crossPair 1 y) (binaryRows A B) n m ↔
      (tpow B m - ((y^n:ℝ):ℂ) • tpow A m).PosSemidef := by
  have h₁ : (1:ℝ) ∈ Set.Icc 0 1 := ⟨zero_le_one,le_rfl⟩
  rw [cross_to_target h₁ hy ha hb n m,one_pow,Complex.ofReal_one,
    ← pure_word_order]
  simp only [one_smul]
  have hA := tensorPowerMat_isQuantumState ha m
  constructor
  · rintro ⟨W,hw,hx,hy'⟩
    rwa [fixed_preparation hA hw hx]
  · intro h
    exact ⟨_,hA,by rw [sub_self]; exact PosSemidef.zero,h⟩

theorem cross_one_right (hx : x ∈ Set.Icc (0:ℝ) 1)
    (ha : IsQuantumState A) (hb : IsQuantumState B) (n m : ℕ) :
    plainBlocks (crossPair x 1) (binaryRows A B) n m ↔
      (tpow A m - ((x^n:ℝ):ℂ) • tpow B m).PosSemidef := by
  have h₁ : (1:ℝ) ∈ Set.Icc 0 1 := ⟨zero_le_one,le_rfl⟩
  rw [cross_to_target hx h₁ ha hb n m,one_pow,Complex.ofReal_one,
    ← pure_word_order]
  simp only [one_smul]
  have hB := tensorPowerMat_isQuantumState hb m
  constructor
  · rintro ⟨W,hw,hx',hy⟩
    rwa [fixed_preparation hB hw hy]
  · intro h
    exact ⟨_,hB,h,by rw [sub_self]; exact PosSemidef.zero⟩

theorem scaled_tpow_order_iff (hy : 0 < y) (ha : A.PosSemidef) (hb : B.PosSemidef)
    (n : ℕ) {m : ℕ} (hm : 0 < m) :
    (tpow B m - ((y^n:ℝ):ℂ) • tpow A m).PosSemidef ↔
      (B - (exp (n*log y / m):ℂ) • A).PosSemidef := by
  let t := (n:ℝ)*log y / m
  have hp := tiltRow_psd ha t
  have he : tpow (tiltRow A t) m = ((y^n:ℝ):ℂ) • tpow A m := by
    rw [tiltRow_tpow,tiltRow,show (m:ℝ)*t = n*log y from
      mul_div_cancel₀ _ (by exact_mod_cast hm.ne' : (m:ℝ) ≠ 0),
      exp_nat_mul,exp_log hy]
  rw [← he]
  exact ⟨tpow_order_reflect hp hb hm,fun h => tpow_mono hp h m⟩

theorem cross_one_left_exp (hy : y ∈ Set.Ioc (0:ℝ) 1)
    (ha : IsQuantumState A) (hb : IsQuantumState B) (n : ℕ) {m : ℕ} (hm : 0 < m) :
    plainBlocks (crossPair 1 y) (binaryRows A B) n m ↔
      (B - (exp (n*log y / m):ℂ) • A).PosSemidef :=
  (cross_one_left ⟨hy.1.le,hy.2⟩ ha hb n m).trans (scaled_tpow_order_iff hy.1 ha.1 hb.1 n hm)

theorem cross_one_right_exp (hx : x ∈ Set.Ioc (0:ℝ) 1)
    (ha : IsQuantumState A) (hb : IsQuantumState B) (n : ℕ) {m : ℕ} (hm : 0 < m) :
    plainBlocks (crossPair x 1) (binaryRows A B) n m ↔
      (A - (exp (n*log x / m):ℂ) • B).PosSemidef :=
  (cross_one_right ⟨hx.1.le,hx.2⟩ ha hb n m).trans (scaled_tpow_order_iff hx.1 hb.1 ha.1 n hm)

end QuantumCommon
