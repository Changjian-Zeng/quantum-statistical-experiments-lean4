import QuantumCommon.BinRoute
import QuantumCommon.BinPaddingBound
import QuantumCommon.BinFlagCounter

/-! A one-step spectral window for noncommuting experiments. -/
noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory QCert Finset
open scoped ComplexOrder
set_option maxHeartbeats 1100000

variable {I G W : Type} [Fintype I] [DecidableEq I] [Fintype G] [DecidableEq G]
  [Fintype W] [DecidableEq W]

omit [Fintype W] [DecidableEq I] in
lemma binCase_eval {J : Matrix I W ℂ} (hj : Jᴴ * J = 1) (z : ℝ) :
    binEval (binEffects J) (fun _ => binSum z 1) = 1 := by
  simpa only [binEval, binSum, sum_range_one, pow_zero, one_smul] using
    (binEffects_sum J).trans hj

lemma binCase_two {A : Sq G} (ha : A.PosDef) (h : A = (2:ℂ) • (1 : Sq G)) (i : G) :
    ha.1.eigenvalues i = 2 := by
  let U : Sq G := ha.1.eigenvectorUnitary
  have hu : Uᴴ * U = 1 := Unitary.coe_star_mul_self _
  have he : Uᴴ * A * U = realDiag ha.1.eigenvalues := by
    calc
      _ = Uᴴ * (U * realDiag ha.1.eigenvalues * Uᴴ) * U :=
        congrArg (fun M => Uᴴ * M * U) (spec_eq ha.1)
      _ = _ := by
        rw [← Matrix.mul_assoc Uᴴ, ← Matrix.mul_assoc Uᴴ, hu, Matrix.one_mul,
          Matrix.mul_assoc, hu, Matrix.mul_one]
  have eq : Uᴴ * A * U = (2:ℂ) • (1 : Sq G) := by
    rw [h, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, hu]
  have hi := congrArg (fun M : Sq G => M i i) (he.symm.trans eq)
  simp [realDiag] at hi
  exact_mod_cast hi

omit [Fintype W] in
theorem binCase_screen {A : Sq I} {J : Matrix I W ℂ} {V : Matrix G W ℂ}
    (ha : State A) (hj : Jᴴ * J = 1) (hv : Vᴴ * V = 1) :
    BinScreen A ((2:ℂ) • (1 : Sq G)) J V 1 := by
  have hr : ((2:ℂ) • (1 : Sq G)).PosDef := PosDef.one.smul (by norm_num)
  refine ⟨ha.1, hr, fun _ => 1, fun _ => 0, 1/2, by norm_num, fun _ => le_rfl,
    fun _ => Nat.zero_le _, ?_, ?_, ?_⟩
  · intro i
    have h := binPadding_eigen_upper ha.1 ha.2 i
    have h' := inv_anti₀ (ha.1.eigenvalues_pos i) h
    simpa using h'
  · intro i
    rw [binCase_two hr rfl i]
    norm_num
  · intro z _ _
    have h₁ : (ha.1.1.eigenvectorUnitary : Sq I) *
        (ha.1.1.eigenvectorUnitary : Sq I)ᴴ = 1 := Unitary.coe_mul_star_self _
    have h₂ : (hr.1.eigenvectorUnitary : Sq G) *
        (hr.1.eigenvectorUnitary : Sq G)ᴴ = 1 := Unitary.coe_mul_star_self _
    rw [binCase_eval, binCase_eval, sub_self]
    · exact PosSemidef.zero
    · rw [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc,
        ← Matrix.mul_assoc _ _ V, h₂, Matrix.one_mul, hv]
    · rw [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc,
        ← Matrix.mul_assoc _ _ J, h₁, Matrix.one_mul, hj]


omit [Fintype W] in
/-- A nonempty anchor rules out a window of width zero, independently
    of the spectra. -/
theorem binCase_no_zero [Nonempty W] {A : Sq I} {R : Sq G} {J : Matrix I W ℂ}
    {V : Matrix G W ℂ} (hv : Vᴴ * V = 1) : ¬ BinScreen A R J V 0 := by
  rintro ⟨_, hr, a, b, _, _, ha, hb, _, _, h⟩
  have ea : a = fun _ => 0 := funext fun i => Nat.eq_zero_of_le_zero (ha i)
  have eb : b = fun _ => 0 := funext fun i => Nat.eq_zero_of_le_zero (hb i)
  rw [ea, eb] at h
  have he := h 1 (by norm_num) (by norm_num)
  have hu : (hr.1.eigenvectorUnitary : Sq G) *
      (hr.1.eigenvectorUnitary : Sq G)ᴴ = 1 := Unitary.coe_mul_star_self _
  have hm : ((hr.1.eigenvectorUnitary : Sq G)ᴴ * V)ᴴ *
      ((hr.1.eigenvectorUnitary : Sq G)ᴴ * V) = 1 := by
    rw [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc,
      ← Matrix.mul_assoc _ _ V, hu, Matrix.one_mul, hv]
  rw [binCase_eval hm] at he
  obtain ⟨i⟩ := ‹Nonempty W›
  have hi := (Complex.nonneg_iff.mp (he.diag_nonneg (i := i))).1
  norm_num [binEval, binSum] at hi

theorem binCase_one (X : Fin 2 → Sq I) :
    Exact X (fun i => tensorPowerMat (X i) 1) := by
  let e : (Fin 1 → I) ≃ I := Equiv.funUnique _ _
  refine ⟨relabel (Equiv.refl _) e (CPTPMap.id I), fun i => ?_⟩
  have he : tensorPowerMat (X i) 1 = (X i).submatrix e e := by
    ext u v
    rw [tensorPowerMat_apply, Fintype.prod_unique]
    rfl
  dsimp only
  rw [he]
  exact (relabel_apply (Equiv.refl _) e (CPTPMap.id I) (X i)).trans (by rw [CPTPMap.id_apply])

def binCase_cost (N : ℕ) : ℝ := 2 * (2^N * binNorm N)

theorem binCase_cost_ge (N : ℕ) : 1 ≤ binCase_cost N := by
  have h : 1 ≤ binNorm N := by
    rw [binNorm_formula]
    have hi := inv_le_one_of_one_le₀ (one_le_pow₀ (show (1:ℝ) ≤ 2 by norm_num) (n := N))
    linarith
  exact one_le_mul_of_one_le_of_one_le (by norm_num)
    (one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) h)

theorem binCase_bound (N : ℕ) :
    ((binCase_cost N : ℂ) • realDiag (binAux N) -
      (binChannel_drop (Fin (N+1)) Unit).apply
        ((2:ℂ) • (1 : Sq (Fin (N+1) × Unit)))).PosSemidef := by
  have he : (binChannel_drop (Fin (N+1)) Unit).apply 1 = 1 := by
    ext i j
    rw [binChannel_drop_apply, Fintype.sum_unique]
    simp [Matrix.one_apply]
  rw [CPTPMap.apply_smul, he, realDiag, ← Matrix.diagonal_one,
    ← diagonal_smul, ← diagonal_smul, diagonal_sub]
  apply Matrix.PosSemidef.diagonal
  intro i
  simp only [Pi.zero_apply, Pi.smul_apply, smul_eq_mul, mul_one, sub_nonneg]
  have h : 2 ≤ binCase_cost N * binAux N i := by
    have hn := binNorm_pos N
    have h₀ : binCase_cost N * binAux N (Fin.last N) = 2 := by
      simp only [binCase_cost, binAux, Fin.val_last]
      field_simp
    exact h₀.ge.trans (mul_le_mul_of_nonneg_left (binAux_min N i)
      (zero_le_one.trans (binCase_cost_ge N)))
  exact_mod_cast h

def binCase_witness (M N : ℕ) :
    BinWitness (binPair M) (binPair N) 1 1 1 (binCase_cost N) := by
  let J : Matrix (Fin (M+1)) Unit ℂ := Matrix.of fun i _ => binAnchor M i
  let V : Matrix (Fin (N+1) × Unit) Unit ℂ := Matrix.of fun i _ => binAnchor N i.1
  have hj : Jᴴ * J = 1 := by
    ext i j
    simpa [J, Matrix.mul_apply, Matrix.one_apply, dotProduct] using binAnchor_unit M
  have hv : Vᴴ * V = 1 := by
    ext i j
    simpa [V, Matrix.mul_apply, Matrix.one_apply, Fintype.sum_prod_type, dotProduct]
      using binAnchor_unit N
  refine {
    H := Fin (M+1), D := Fin (N+1), E := Unit, W := Unit,
    A := realDiag (binAux M), B := realDiag (binAux N), Z := 1, J := J, V := V,
    R := (2:ℂ) • 1, inState := binStart_states M 0, outState := binStart_states N 0,
    isoJ := hj, isoV := hv, scale := binCase_cost_ge N,
    pre := ?_, post := ?_, marginal := binCase_bound N, screen := binCase_screen (binAux_state M) hj hv }
  · have he : J * (1 : Sq Unit) * Jᴴ = vecProj (binAnchor M) := by
      ext i j
      simp [J, Matrix.mul_apply, vecProj_apply]
    rw [he]
    exact single_copy_out (binPair M)
  · have he : (CPTPMap.ofIsometry V hv).apply 1 = vecProj (binAnchor N) := by
      ext i j
      rw [CPTPMap.ofIsometry_apply, Matrix.mul_one]
      simp [V, Matrix.mul_apply, vecProj_apply]
    rw [he]
    exact binCase_one (binPair N)


theorem binCase_noncomm (N : ℕ) (hN : 0 < N) :
    ¬ Commute (binPair N 0) (binPair N 1) := by
  intro h
  let i : Fin (N+1) := ⟨0, by omega⟩
  let j : Fin (N+1) := Fin.last N
  have he : (realDiag (binAux N) * vecProj (binAnchor N)) i j =
      (vecProj (binAnchor N) * realDiag (binAux N)) i j :=
    congrArg (fun P : Sq (Fin (N+1)) => P i j) h.eq
  rw [realDiag, diagonal_mul, mul_diagonal, mul_comm _ ((binAux N j):ℂ)] at he
  have hu : vecProj (binAnchor N) i j ≠ 0 := by
    rw [vecProj_apply]
    exact mul_ne_zero (binAnchor_pos N i).ne' (star_ne_zero.mpr (binAnchor_pos N j).ne')
  have hh := Complex.ofReal_injective (mul_right_cancel₀ hu he)
  have hlt : binAux N j < binAux N i := by
    have hn := binNorm_pos N
    simp only [i, j, binAux, Fin.val_last, pow_zero, one_mul]
    exact (inv_lt_inv₀ (by positivity) hn).mpr
      (lt_mul_of_one_lt_left hn (one_lt_pow₀ (by norm_num) hN.ne'))
  exact hlt.ne hh.symm

theorem binCase_gap (M : ℕ) (hM : 0 < M) :
    ¬ LinearMap.range (binPair M 0).mulVecLin ≤ LinearMap.range (binPair M 1).mulVecLin := by
  intro h
  have he : binFlagProj (binPair M 1) * binPair M 0 = binPair M 0 := by
    apply Matrix.ext_of_mulVec_single
    intro i
    rw [← Matrix.mulVec_mulVec]
    exact arcOrbitProj_fix (h ⟨_,rfl⟩)
  have hu : binMiss (binPair M 0) (binPair M 1) < 1 := by
    change binMiss (realDiag (binAux M)) (vecProj (binAnchor M)) < 1
    rw [binFlag_overlap, div_lt_iff₀ (binNorm_pos M), one_mul]
    have h : 1 ≤ binNorm M := by
      rw [binNorm_formula]
      have hi := inv_le_one_of_one_le₀ (one_le_pow₀ (show (1:ℝ) ≤ 2 by norm_num) (n := M))
      linarith
    exact (pow_lt_one₀ (by norm_num) (by norm_num) hM.ne').trans_le h
  rw [binMiss, he, show (binPair M 0).trace = 1 from (binStart_states M 0).2,
    Complex.one_re] at hu
  exact lt_irrefl _ hu

theorem binCase_delivery (M N : ℕ) (hM : 0 < M) :
    BinOutput (binPair M) (binPair N) 1 1 1 (binCase_cost N) :=
  binWitness_strict (binStart_states M) (binStart_states N)
    (binCase_gap M hM) (binCase_witness M N)

end QuantumCommon

/-! The spectral certificate succeeds between two noncommuting pairs
    even though a direct one-copy conversion is impossible. -/
namespace QuantumCommon
open Matrix BlockDiagMemory QCert
open scoped ComplexOrder
set_option maxHeartbeats 1200000

theorem binCase_miss_order (M N j : ℕ)
    (h : Exact (fun i => tensorPowerMat (binPair M i) j) (binPair N)) :
    (binFailure (binPair M))^j ≤ binFailure (binPair N) := by
  obtain ⟨T, hT⟩ := h
  obtain ⟨he, hz, hx, _, _⟩ := binMiss_data (Z := binPair N 1)
    (X := binPair N 0) (binStart_states N 0)
  have hv := binMiss_optimal j (X := binPair M 0) (Z := binPair M 1)
    (binStart_states M 0) (binStart_states M 1) (binFlag_pull T he)
    (by rw [mean_dual_pairing, hT, hz])
  rw [Matrix.sub_mul, Matrix.one_mul, trace_sub, mean_dual_pairing, hT, hx,
    tensorPowerMat_trace, show (binPair M 0).trace = 1 from (binStart_states M 0).2, one_pow, Complex.sub_re, Complex.one_re,
    Complex.ofReal_re, sub_sub_cancel] at hv
  exact hv

theorem binCase_scale : binFailure (binPair 1) = 1/2 ∧
    binFailure (binPair 2) = 9/28 ∧ binCase_cost 2 = 14 := by
  change binMiss (realDiag (binAux 1)) (vecProj (binAnchor 1)) = 1/2 ∧
    binMiss (realDiag (binAux 2)) (vecProj (binAnchor 2)) = 9/28 ∧ _
  norm_num [binFlag_overlap, binNorm_formula, binCase_cost]

theorem binCase_direct_false : ¬ plainBlocks (binPair 1) (binPair 2) 1 1 := by
  intro h
  have he := binCase_miss_order 1 2 1 ((plain_one_iff _ _ _).mp h)
  rw [binCase_scale.1, binCase_scale.2.1] at he
  norm_num at he

theorem binCase_five : plainBlocks (binPair 1) (binPair 2) 5 1 := by
  have h := binCase_delivery 1 2 (by decide)
  unfold BinOutput at h
  have hf : binFlagCount 14 (1/2) = 4 := by
    have he (j : ℕ) := binFlag_count j (c := 14) (q := 1/2)
      (by norm_num) (by norm_num) (by norm_num)
    have hl := (he 4).mp (by norm_num)
    have hu := mt (he 3).mpr (by norm_num)
    omega
  rw [binCase_scale.1, binCase_scale.2.2, hf] at h
  have h0 : binStartCount (binLength 1) (1/2) = 0 := by simp [binLength, binStartCount]
  rw [h0] at h
  exact h.allLengths 5


/-- The route's five-copy guarantee above is not optimal. In this case
    direct preparation from the binary test already succeeds at two. -/
theorem binCase_two_copies : plainBlocks (binPair 1) (binPair 2) 2 1 := by
  have hq : binMiss (binPair 1 0) (binPair 1 1) = 1/2 := binCase_scale.1
  have he (p : ℕ) := binStart_count 2 p (q := 1/2) (by norm_num) (by norm_num)
  have hl := (he 2).mp (by norm_num [binNorm_formula])
  have hu := mt (he 1).mpr (by norm_num [binNorm_formula])
  have hp : binStartCount 2 (1/2) = 2 := by omega
  have h := binStart_auto (X := binPair 1) 2 (binStart_states 1) (by rw [hq]; norm_num)
  rw [hq, hp] at h
  exact (plain_one_iff _ _ _).mpr h

theorem binCase_minimum :
    IsLeast {j | plainBlocks (binPair 1) (binPair 2) j 1} 2 := by
  refine ⟨binCase_two_copies, ?_⟩
  intro j hj
  have he := binCase_miss_order 1 2 j ((plain_one_iff _ _ _).mp hj)
  rw [binCase_scale.1, binCase_scale.2.1] at he
  by_contra! h
  interval_cases j <;> norm_num at he

end QuantumCommon
