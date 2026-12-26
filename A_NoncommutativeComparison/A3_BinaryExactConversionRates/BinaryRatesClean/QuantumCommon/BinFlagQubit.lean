import QuantumCommon.BinFlagCounter

/-! A fixed two-dimensional alphabet separates direct preparation
from preparation through a finite classical alphabet. -/
noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory QCert
open scoped ComplexOrder
set_option maxHeartbeats 1200000

def binFlagQubit (t : ℝ) : Sq (Fin 2) := realDiag ![1-t,t]

def binFlagPlus : Sq (Fin 2) := vecProj (binAnchor 1)

theorem binFlagPlus_state : IsQuantumState binFlagPlus := binStart_states 1 1

theorem binFlagQubit_state {t : ℝ} (ht : 0 < t) (hu : t < 1) :
    State (binFlagQubit t) := by
  constructor
  · apply realDiag_pos
    intro i
    fin_cases i
    · exact sub_pos.mpr hu
    · exact ht
  · simp [binFlagQubit, realDiag, trace_diagonal, Fin.sum_univ_two]

theorem binFlagQubit_valid {t : ℝ} (ht : 0 < t) (hu : t < 1) :
    IsQuantumState (binFlagQubit t) :=
  ⟨(binFlagQubit_state ht hu).1.posSemidef,(binFlagQubit_state ht hu).2⟩

theorem binFlagPlus_entries (i j : Fin 2) : binFlagPlus i j = 1/2 := by
  have h : binAnchor 1 i = binAnchor 1 j := by
    fin_cases i <;> fin_cases j <;> norm_num [binAnchor, binWeight]
  rw [binFlagPlus, vecProj_apply, h, mul_comm, binAnchor_weight]
  fin_cases j <;> norm_num [binWeight]

theorem binFlagQubit_miss (t : ℝ) : binMiss (binFlagQubit t) binFlagPlus = 1/2 := by
  have e : binFlagProj binFlagPlus = binFlagPlus := binFlagProj_anchor 1
  rw [binMiss, e]
  simp [binFlagQubit, realDiag, Matrix.trace, Fin.sum_univ_two, binFlagPlus_entries,
    Complex.mul_re]
  ring

theorem binFlagQubit_support {t : ℝ} (ht : 0 < t) (hu : t < 1) :
    LinearMap.range binFlagPlus.mulVecLin < LinearMap.range (binFlagQubit t).mulVecLin := by
  apply lt_of_le_not_ge
  · have h : LinearMap.range (binFlagQubit t).mulVecLin = ⊤ :=
      LinearMap.range_eq_top.mpr
        (Matrix.mulVec_surjective_iff_isUnit.mpr (binFlagQubit_state ht hu).1.isUnit)
    rw [h]
    exact le_top
  intro h
  have hm : binFlagProj binFlagPlus * binFlagQubit t = binFlagQubit t := by
    apply Matrix.ext_of_mulVec_single
    intro i
    rw [← Matrix.mulVec_mulVec]
    exact arcOrbitProj_fix (h ⟨_,rfl⟩)
  have e := binFlagQubit_miss t
  rw [binMiss, hm, (binFlagQubit_state ht hu).2, Complex.one_re] at e
  norm_num at e

theorem binFlagQubit_rank {t : ℝ} (ht : 0 < t) (hu : t < 1) (a : ℝ) :
    (binFlagQubit t - (a:ℂ) • binFlagPlus).PosSemidef ↔ a ≤ 2*t*(1-t) := by
  let d : Fin 2 → ℝ := ![1-t,t]
  let w := fun i => ((d i)⁻¹:ℂ) * binAnchor 1 i
  have hp (i : Fin 2) : 0 < d i := by
    fin_cases i
    · exact sub_pos.mpr hu
    · exact ht
  have hw : binFlagQubit t *ᵥ w = binAnchor 1 := by
    funext i
    change (realDiag d *ᵥ w) i = _
    rw [realDiag, mulVec_diagonal]
    exact mul_inv_cancel_left₀ (Complex.ofReal_ne_zero.mpr (hp i).ne') _
  have h₁ (i : Fin 2) : star (w i) * binAnchor 1 i = ((d i)⁻¹:ℂ) * (1/2) := by
    simp only [w, star_mul, star_inv₀, Complex.star_def, Complex.conj_ofReal]
    rw [mul_comm _ (_⁻¹), mul_assoc, ← Complex.star_def, binAnchor_weight]
    fin_cases i <;> norm_num [binWeight]
  have he : star w ⬝ᵥ binAnchor 1 = ((2*t*(1-t) : ℝ):ℂ)⁻¹ := by
    simp only [dotProduct, Pi.star_apply, h₁, Fin.sum_univ_two]
    change ((↑(1-t:ℝ):ℂ)⁻¹ * (1/2) + (t:ℂ)⁻¹ * (1/2)) = _
    have hn : (t:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
    have hs : 1 - (t:ℂ) ≠ 0 := by exact_mod_cast (sub_pos.mpr hu).ne'
    push_cast
    field_simp
    ring
  have hpos : 0 < 2*t*(1-t) := by have := sub_pos.mpr hu; positivity
  rw [← Complex.ofReal_inv] at he
  simpa only [binFlagPlus, one_div, inv_inv] using
    binStart_rankOne (binFlagQubit_valid ht hu).1 hw (inv_pos.mpr hpos) he a

theorem binFlagQubit_flip (t : ℝ) :
    ∃ T : CPTPMap (Fin 2) (Fin 2), T.apply (binFlagQubit t) = binFlagQubit (1-t) ∧
      T.apply binFlagPlus = binFlagPlus := by
  let e := Equiv.swap (0:Fin 2) 1
  let T := relabel (Equiv.refl _) e (CPTPMap.id (Fin 2))
  have h (X : Sq (Fin 2)) : T.apply X = X.submatrix e e := by
    simpa [T] using relabel_apply (Equiv.refl _) e (CPTPMap.id (Fin 2)) X
  refine ⟨T, ?_, ?_⟩
  · rw [h]
    ext i j : 1
    fin_cases i <;> fin_cases j <;> simp [binFlagQubit, realDiag, e]
  · rw [h]
    ext i j : 1
    rw [submatrix_apply, binFlagPlus_entries, binFlagPlus_entries]

/-- A mixture of the identity and a bit flip strictly changes the
faithful row and fixes the pure row. -/
theorem binFlagQubit_direct {t : ℝ} (ht : 0 < t) (hu : t ≤ 1/2) :
    Exact ![binFlagQubit (t/2),binFlagPlus] ![binFlagQubit t,binFlagPlus] := by
  obtain ⟨T,hT,hP⟩ := binFlagQubit_flip (t/2)
  let s := t/(2*(1-t))
  have hpos : 0 < 2*(1-t) := by linarith
  have h₀ : 0 ≤ s := (div_pos ht hpos).le
  have h₁ : s ≤ 1 := (div_le_iff₀ hpos).mpr (by linarith)
  have hs : (s:ℂ) * (2*(1-(t:ℂ))) = t := by
    exact_mod_cast div_mul_cancel₀ t hpos.ne'
  refine ⟨CPTPMap.convexComb (CPTPMap.id _) T s h₀ h₁, fun i => ?_⟩
  rw [CPTPMap.convexComb_apply, CPTPMap.id_apply]
  fin_cases i
  · change ((1-s:ℝ):ℂ) • binFlagQubit (t/2) + (s:ℂ) • T.apply (binFlagQubit (t/2)) =
      binFlagQubit t
    rw [hT]
    ext i j : 1
    fin_cases i <;> fin_cases j <;> simp [binFlagQubit,realDiag]
    · linear_combination -hs / 2
    · linear_combination hs / 2
  · change ((1-s:ℝ):ℂ) • binFlagPlus + (s:ℂ) • T.apply binFlagPlus = binFlagPlus
    rw [hP, ← add_smul, Complex.ofReal_sub, Complex.ofReal_one, sub_add_cancel, one_smul]

end QuantumCommon
