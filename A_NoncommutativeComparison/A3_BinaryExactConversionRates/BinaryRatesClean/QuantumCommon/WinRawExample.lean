import QuantumCommon.WinFaceRankPower

/-! An actual one-to-two protocol with an exponential Kraus minimum
    on the uncompressed anchor spaces even at equal block lengths. -/
noncomputable section
namespace QuantumCommon
open Matrix QCert BlockDiagMemory
open scoped ComplexOrder
set_option maxHeartbeats 1200000

def winRawXlaw : Fin 2 → Fin 2 → ℝ := ![![1/32,31/32], ![1,0]]
def winRawYlaw : Fin 2 → Fin 2 → ℝ := ![![1/4,3/4], ![1/2,1/2]]

def winRawX (i : Fin 2) : Sq (Fin 2) := realDiag (winRawXlaw i)
def winRawY (i : Fin 2) : Sq (Fin 2) := realDiag (winRawYlaw i)

theorem winRawX_pos : (winRawX 0).PosDef := by
  apply realDiag_pos
  intro i
  fin_cases i <;> norm_num [winRawXlaw]

theorem winRawY_pos (i : Fin 2) : (winRawY i).PosDef := by
  apply realDiag_pos
  intro j
  fin_cases i <;> fin_cases j <;> norm_num [winRawYlaw]

theorem winRawX_pure : winRawX 1 = vecProj ![(1:ℂ),0] := by
  ext i j : 1
  fin_cases i <;> fin_cases j <;>
    norm_num [winRawX, realDiag, winRawXlaw, vecProj_apply, diagonal_apply]

theorem winRawX_state (i : Fin 2) : IsQuantumState (winRawX i) := by
  constructor
  · fin_cases i
    · exact winRawX_pos.posSemidef
    · change (winRawX 1).PosSemidef
      rw [winRawX_pure]
      exact vecProj_posSemidef _
  · fin_cases i <;> norm_num [winRawX, realDiag, trace_diagonal, Fin.sum_univ_two, winRawXlaw]

theorem winRawY_state (i : Fin 2) : IsQuantumState (winRawY i) := by
  refine ⟨(winRawY_pos i).posSemidef, ?_⟩
  fin_cases i <;> norm_num [winRawY, realDiag, trace_diagonal, Fin.sum_univ_two, winRawYlaw]

def winRawPair (i : Fin 2) := tensorPowerMat (winRawY i) 2

theorem winRawPair_state (i : Fin 2) : IsQuantumState (winRawPair i) :=
  tensorPowerMat_isQuantumState (winRawY_state i) 2

def winRawOther : Sq (Fin 2 → Fin 2) :=
  (32/31:ℂ) • (winRawPair 0 - (1/32:ℂ) • winRawPair 1)

theorem winRawOther_pos : winRawOther.PosDef := by
  have hp (w : Fin 2 → Fin 2) :
      0 < law (winRawYlaw 0) 2 w - 1/32 * law (winRawYlaw 1) 2 w := by
    simp only [law, Fin.prod_univ_two]
    generalize w 0 = i
    generalize w 1 = j
    fin_cases i <;> fin_cases j <;> norm_num [winRawYlaw]
  have he : winRawPair 0 - (1/32:ℂ) • winRawPair 1 =
      realDiag (fun w => law (winRawYlaw 0) 2 w - 1/32 * law (winRawYlaw 1) 2 w) := by
    unfold winRawPair winRawY realDiag
    rw [law_diag, law_diag, ← diagonal_smul, diagonal_sub]
    simp only [Pi.smul_apply, smul_eq_mul, Complex.ofReal_sub,
      Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat]
  rw [winRawOther, he]
  exact (realDiag_pos hp).smul (by norm_num : (0:ℂ) < 32/31)

theorem winRawOther_state : IsQuantumState winRawOther := by
  refine ⟨winRawOther_pos.posSemidef, ?_⟩
  rw [winRawOther, trace_smul, trace_sub, trace_smul, (winRawPair_state 0).2,
    (winRawPair_state 1).2, smul_eq_mul, smul_eq_mul]
  norm_num

theorem winRaw_prepare : Exact winRawX winRawPair := by
  apply (diagonal_exact_iff (fun i j => (winRawXlaw i j : ℂ)) winRawPair).mpr
  refine ⟨![winRawPair 1,winRawOther], ?_, ?_⟩
  · intro i
    fin_cases i
    · exact winRawPair_state 1
    · exact winRawOther_state
  · intro i
    rw [Fin.sum_univ_two]
    fin_cases i
    · change ((1/32:ℝ):ℂ) • winRawPair 1 + ((31/32:ℝ):ℂ) • winRawOther = winRawPair 0
      rw [winRawOther, smul_smul, show ((31/32:ℝ):ℂ) * (32/31) = 1 by norm_num,
        one_smul, show ((1/32:ℝ):ℂ) = 1/32 by norm_num, add_sub_cancel]
    · simp [winRawXlaw]

theorem winRaw_one_two : plainBlocks winRawX winRawY 1 2 := by
  let e : (Fin 1 → Fin 2) ≃ Fin 2 :=
    ⟨fun w => w 0, fun i _ => i, fun w => funext fun j => congrArg w (Subsingleton.elim 0 j),
      fun _ => rfl⟩
  have he (i : Fin 2) : (winRawX i).submatrix e e = tensorPowerMat (winRawX i) 1 := by
    ext a b
    simp [Matrix.submatrix_apply, tensorPowerMat_apply, e]
  have h := (common_relabel_iff e (Equiv.refl _) winRawX winRawPair).mp winRaw_prepare
  simp only [he] at h
  exact h

theorem winRaw_stable : BlockStable (plainBlocks winRawX winRawY) :=
  plain_stable _ _ (fun i => (winRawX_state i).2) (fun i => (winRawY_state i).2)

theorem winRaw_twice (n : ℕ) : plainBlocks winRawX winRawY n (2*n) := by
  simpa only [one_mul] using repeat_block winRaw_stable winRaw_one_two n

theorem winRaw_equal (n : ℕ) : plainBlocks winRawX winRawY n n :=
  winRaw_stable.down (winRaw_twice n) (by omega)

theorem winRaw_rate : 2 ≤ CatalystCenterPetz.asymptoticRateOf (plainBlocks winRawX winRawY) := by
  rw [rate_eq_blocks winRaw_stable]
  have h : (2:ℝ) ∈ blockSlopes (plainBlocks winRawX winRawY) :=
    ⟨1,2,by norm_num,winRaw_one_two,by norm_num⟩
  exact le_trans (by norm_num : 2 ≤ ENNReal.ofReal 2) (le_sSup ⟨2,h,rfl⟩)

theorem winRaw_face {X : Fin 2 → Sq (Fin 2)} (hx : ∀ i, IsQuantumState (X i))
    (hp : (X 0).PosDef) (n : ℕ) :
    Nonempty (WinFace (fun i => tensorPowerMat (X i) n)) := by
  apply winFace_blocks hx _ n
  intro x _
  exact Matrix.mulVec_surjective_iff_isUnit.mpr hp.isUnit x

abbrev WinRawInput (n : ℕ) := WinFace (fun i => tensorPowerMat (winRawX i) n)
abbrev WinRawOutput (n : ℕ) := WinFace (fun i => tensorPowerMat (winRawY i) n)

theorem winRaw_rank {n : ℕ} (u : WinRawInput n) (v : WinRawOutput n)
    (Ψ : CPTPMap u.W v.W) (h : Ψ.apply u.core = v.core) : winKrausCount Ψ = 2^n := by
  simpa only [Fintype.card_fin] using
    winFace_rank_power u v Ψ winRawX_pure (winRawY_pos 1) h

theorem winRaw_attained (n : ℕ) :
    ∃ (u : WinRawInput n) (v : WinRawOutput n) (Ψ : CPTPMap u.W v.W),
      Ψ.apply u.core = v.core ∧ winKrausCount Ψ = 2^n := by
  obtain ⟨u⟩ := winRaw_face winRawX_state winRawX_pos n
  obtain ⟨v⟩ := winRaw_face winRawY_state (winRawY_pos 0) n
  have hu := (winFace_full u (fun i => tensorPowerMat_isQuantumState (winRawX_state i) n)).2.1
  have hv := (winFace_full v (fun i => tensorPowerMat_isQuantumState (winRawY_state i) n)).2.1
  obtain ⟨Ψ,hΨ⟩ := constant_state_channel u.W v.core ⟨hv.1.posSemidef,hv.2⟩
  have he : Ψ.apply u.core = v.core := by rw [hΨ,hu.2,one_smul]
  exact ⟨u,v,Ψ,he,winRaw_rank u v Ψ he⟩

/-- The anchor equation is attained. All its solutions have the same
    Kraus minimum. In particular this holds for any joint solution. -/
theorem winRaw_example :
    (∀ i, IsQuantumState (winRawX i)) ∧ (∀ i, IsQuantumState (winRawY i)) ∧
    winRawX 1 = vecProj ![(1:ℂ),0] ∧ (winRawY 1).PosDef ∧
    plainBlocks winRawX winRawY 1 2 ∧
    1 < CatalystCenterPetz.asymptoticRateOf (plainBlocks winRawX winRawY) ∧
    ∀ n : ℕ, plainBlocks winRawX winRawY n (2*n) ∧ plainBlocks winRawX winRawY n n ∧
      (∃ (u : WinRawInput n) (v : WinRawOutput n) (Ψ : CPTPMap u.W v.W),
        Ψ.apply u.core = v.core ∧ winKrausCount Ψ = 2^n) ∧
      (∀ (u : WinRawInput n) (v : WinRawOutput n) (Ψ : CPTPMap u.W v.W),
        Ψ.apply u.core = v.core → winKrausCount Ψ = 2^n) ∧
      ∀ (u : WinRawInput n) (v : WinRawOutput n) (Ψ : CPTPMap u.W v.W) (c : ℝ),
        WinMeets u v Ψ c → winKrausCount Ψ = 2^n := by
  refine ⟨winRawX_state,winRawY_state,winRawX_pure,winRawY_pos 1,winRaw_one_two,
    lt_of_lt_of_le (by norm_num) winRaw_rate, fun n => ⟨winRaw_twice n,winRaw_equal n,
      winRaw_attained n,winRaw_rank,?_⟩⟩
  intro u v Ψ c h
  exact winFace_rank_qubit u v Ψ winRawX_pure (winRawY_pos 1) h

end QuantumCommon
