import QuantumCommon.AltQuad

/-! Sharp scalar threshold for a common one-dimensional anchor. -/
noncomputable section
namespace QuantumCommon
open Matrix QCert BlockDiagMemory
open scoped ComplexOrder
set_option maxHeartbeats 450000

variable {p t c s : ℝ}

theorem altPin_scalar_iff (hp : 0 < p) (ht : 0 < t) (hs : s ≠ 0) :
    0 ≤ s⁻¹ * (p^(-s) - t^(-s)) ↔ p ≤ t := by
  refine ⟨fun he => ?_, fun h => winRawMoments_scalar hp h s⟩
  by_contra! h
  rcases lt_or_gt_of_ne hs with hn | hn
  · exact he.not_gt (mul_neg_of_neg_of_pos (inv_lt_zero.mpr hn)
      (sub_pos.mpr (Real.rpow_lt_rpow ht.le h (neg_pos.mpr hn))))
  · exact he.not_gt (mul_neg_of_pos_of_neg (inv_pos.mpr hn)
      (sub_neg.mpr (Real.rpow_lt_rpow_of_neg ht h (neg_neg_of_pos hn))))

theorem altPin_read_iff {I G : Type} [Fintype I] [DecidableEq I] [Fintype G] [DecidableEq G]
    {X : Fin 2 → Sq I} {Y : Fin 2 → Sq G} (u : WinFace X) (v : WinFace Y)
    (Ψ : CPTPMap u.W v.W) (hp : 0 < p) (ht : 0 < t) (hc : 0 < c) (hs : s ≠ 0)
    (hu : u.columnᴴ * mpow (X 0) (-s) * u.column = p^(-s) • (1 : Sq u.W))
    (hv : v.columnᴴ * mpow (Y 0) (-s) * v.column = t^(-s) • (1 : Sq v.W)) :
    WinReads u v Ψ c s ↔ p ≤ c*t := by
  have h (a : ℝ) : meanDualApply Ψ (a • (1 : Sq v.W)) = a • (1 : Sq u.W) := by
    simp only [meanDualApply, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
      ← Finset.smul_sum, Ψ.trace_preserving]
  rw [WinReads, hu, hv, h, smul_smul, ← Real.mul_rpow hc.le ht.le, ← sub_smul, smul_smul,
    ← altPin_scalar_iff hp (mul_pos hc ht) hs]
  refine ⟨fun e => ?_, fun e => PosSemidef.one.smul e⟩
  obtain ⟨i⟩ := u.nw
  have hd := (Complex.nonneg_iff.mp (e.diag_nonneg (i := i))).1
  simpa [Complex.real_smul] using hd

def altPinPair (p : ℝ) : Fin 2 → Sq (Fin 2) :=
  ![realDiag ![p,1-p], vecProj ![(1:ℂ),0]]

def altPinColumn : Matrix (Fin 2) Unit ℂ := Matrix.of fun i _ => ![(1:ℂ),0] i

theorem altPin_positive (hp : 0 < p) (hp' : p < 1) : ∀ i, 0 < ![p,1-p] i := by
  intro i
  fin_cases i
  · exact hp
  · exact sub_pos.mpr hp'

theorem altPinPair_state (hp : 0 < p) (hp' : p < 1) (i : Fin 2) :
    IsQuantumState (altPinPair p i) := by
  fin_cases i
  · refine ⟨(realDiag_pos (altPin_positive hp hp')).posSemidef,?_⟩
    simp [altPinPair,realDiag,Fin.sum_univ_two]
  · refine ⟨vecProj_posSemidef ![(1:ℂ),0],?_⟩
    simp [altPinPair,vecProj_trace,Fin.sum_univ_two]

theorem altPinColumn_isometry : altPinColumnᴴ * altPinColumn = 1 := by
  ext i j : 1
  simp [altPinColumn, Matrix.mul_apply, Fin.sum_univ_two]

theorem altPinColumn_anchor (p : ℝ) : altPinColumn * altPinColumnᴴ = altPinPair p 1 := by
  ext i j : 1
  simp [altPinColumn, Matrix.mul_apply, altPinPair, vecProj_apply]

def altPinFace (hp : 0 < p) (hp' : p < 1) : WinFace (altPinPair p) where
  H := Fin 2
  W := Unit
  U := 1
  J := altPinColumn
  hu := by simp
  hj := altPinColumn_isometry
  fixed := by simp
  anchor := by
    simp only [conjTranspose_one, Matrix.one_mul, Matrix.mul_one, ← altPinColumn_anchor p]
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc altPinColumnᴴ, altPinColumn_isometry, Matrix.one_mul]
  weakPos := by
    simp only [conjTranspose_one, Matrix.one_mul, Matrix.mul_one]
    exact realDiag_pos (altPin_positive hp hp')
  corePos := by
    simp only [conjTranspose_one, Matrix.one_mul, Matrix.mul_one, ← altPinColumn_anchor p]
    rw [← Matrix.mul_assoc, altPinColumn_isometry, Matrix.one_mul, altPinColumn_isometry]
    exact PosDef.one

theorem altPinFace_core (hp : 0 < p) (hp' : p < 1) :
    (altPinFace hp hp').core = (1 : Sq Unit) := by
  let U := (1 : Sq (Fin 2))
  change altPinColumnᴴ * (Uᴴ * altPinPair p 1 * U) * altPinColumn = (1 : Sq Unit)
  simp only [U,conjTranspose_one, Matrix.one_mul, Matrix.mul_one, ← altPinColumn_anchor p]
  rw [← Matrix.mul_assoc, altPinColumn_isometry, Matrix.one_mul, altPinColumn_isometry]

theorem altPinFace_power (hp : 0 < p) (hp' : p < 1) (r : ℝ) :
    (altPinFace hp hp').columnᴴ * mpow (altPinPair p 0) r * (altPinFace hp hp').column =
      p^r • (1 : Sq Unit) := by
  let V := (1 : Sq (Fin 2)) * altPinColumn
  change Vᴴ * mpow (realDiag ![p,1-p]) r * V = p^r • (1 : Sq Unit)
  rw [mpow_diag (altPin_positive hp hp')]
  ext i j : 1
  simp [V, altPinColumn, realDiag, Matrix.mul_apply, Fin.sum_univ_two,
    Complex.real_smul]

variable (hp : 0 < p) (hp' : p < 1) (ht : 0 < t) (ht' : t < 1)

theorem altPinFace_read (Ψ : CPTPMap (altPinFace hp hp').W (altPinFace ht ht').W)
    (hc : 0 < c) (hs : s ≠ 0) :
    WinReads (altPinFace hp hp') (altPinFace ht ht') Ψ c s ↔ p/t ≤ c := by
  rw [div_le_iff₀ ht]
  exact altPin_read_iff _ _ Ψ hp ht hc hs (altPinFace_power hp hp' _) (altPinFace_power ht ht' _)

theorem altPinFace_anchor (Ψ : CPTPMap (altPinFace hp hp').W (altPinFace ht ht').W) :
    Ψ.apply (altPinFace hp hp').core = (altPinFace ht ht').core := by
  let T : CPTPMap Unit Unit := Ψ
  let A : Sq Unit := (altPinFace hp hp').core
  let B : Sq Unit := (altPinFace ht ht').core
  change T.apply A = B
  have ha : A = 1 := altPinFace_core hp hp'
  have hb : B = 1 := altPinFace_core ht ht'
  rw [ha,hb]
  have h := T.apply_trace 1
  ext i j : 1
  simpa [Matrix.trace] using h

theorem altPinFace_meets (Ψ : CPTPMap (altPinFace hp hp').W (altPinFace ht ht').W) :
    WinMeets (altPinFace hp hp') (altPinFace ht ht') Ψ c ↔ max 1 (p/t) ≤ c := by
  rw [max_le_iff]
  constructor
  · intro h
    exact ⟨h.2.1, (altPinFace_read hp hp' ht ht' Ψ (zero_lt_one.trans_le h.2.1)
      one_ne_zero).mp (h.2.2 1 (by norm_num) le_rfl one_ne_zero)⟩
  · rintro ⟨hc,h⟩
    exact ⟨altPinFace_anchor hp hp' ht ht' Ψ, hc, fun _ _ _ hs =>
      (altPinFace_read hp hp' ht ht' Ψ (zero_lt_one.trans_le hc) hs).mpr h⟩

theorem altPinFace_feasible :
    (∃ Ψ, WinMeets (altPinFace hp hp') (altPinFace ht ht') Ψ c) ↔ max 1 (p/t) ≤ c := by
  constructor
  · rintro ⟨Ψ,h⟩
    exact (altPinFace_meets hp hp' ht ht' Ψ).mp h
  · intro h
    exact ⟨CPTPMap.id Unit, (altPinFace_meets hp hp' ht ht' _).mpr h⟩

theorem altPinFace_grid (hc : 0 < c) (T : Finset ℚ) (hn : ∃ q ∈ T, q ≠ 0) :
    (∃ C, WinSDP (altPinFace hp hp') (altPinFace ht ht') c T C) ↔ p/t ≤ c := by
  constructor
  · rintro ⟨C,hC⟩
    obtain ⟨Ψ,_,_,he⟩ := winSDP_iff.mp hC
    obtain ⟨q,hq,hq'⟩ := hn
    exact (altPinFace_read hp hp' ht ht' Ψ hc (by exact_mod_cast hq' : (q:ℝ) ≠ 0)).mp (he q hq)
  · intro h
    let Ψ : CPTPMap (altPinFace hp hp').W (altPinFace ht ht').W := CPTPMap.id Unit
    refine ⟨_,winSDP_iff.mpr ⟨Ψ,rfl,altPinFace_anchor hp hp' ht ht' Ψ,?_⟩⟩
    intro q _
    by_cases hq : (q : ℝ) = 0
    · rw [WinReads,hq,_root_.inv_zero,zero_smul]
      exact PosSemidef.zero
    exact (altPinFace_read hp hp' ht ht' Ψ hc hq).mpr h

end QuantumCommon
