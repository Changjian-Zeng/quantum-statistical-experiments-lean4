import QuantumCommon.AtReturn
import QuantumCommon.AtLaw

noncomputable section
namespace QuantumCommon
open Matrix QCert BlockDiagMemory Real
open scoped ComplexOrder MatrixOrder
set_option maxHeartbeats 1800000

variable {I D : Type} [Fintype I] [Fintype D] [DecidableEq D]
    [DecidableEq I] [Nonempty I] [Nonempty D]

omit [Fintype I] [DecidableEq I] [Nonempty I] [DecidableEq D] in
theorem atReturn_average (Y : Sq I) (X : D → Sq I) (h : ∀ g, X g ≤ Y) :
    (∑ g, ((Fintype.card D:ℂ)⁻¹) • X g) ≤ Y := by
  rw [← Finset.smul_sum]
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun g _ => h g)
  rw [Finset.sum_const,Finset.card_univ,← Nat.cast_smul_eq_nsmul ℂ] at hs
  have hpos : (0:ℂ) < (Fintype.card D:ℂ) := by exact_mod_cast Fintype.card_pos
  have ht := ((sub_nonneg.mpr hs).posSemidef.smul (inv_nonneg.mpr hpos.le)).nonneg
  rw [smul_sub,smul_smul,inv_mul_cancel₀ hpos.ne',one_smul] at ht
  exact sub_nonneg.mp ht

omit [DecidableEq I] [Nonempty I] in
theorem atReturn_cost {Y W : Sq I} {r l : ℝ}
    (hy : IsQuantumState Y) (hw : (Wᴴ*W).trace = (r:ℂ))
    (hz : (l:ℂ) • (W*Wᴴ) ≤ Y) : r*l ≤ 1 := by
  have h := (Complex.nonneg_iff.mp (sub_nonneg.mpr hz).posSemidef.trace_nonneg).1
  rw [trace_sub,hy.2,trace_smul,trace_mul_comm,hw,smul_eq_mul,← Complex.ofReal_mul,
    Complex.sub_re,Complex.one_re,Complex.ofReal_re] at h
  rw [mul_comm]
  exact sub_nonneg.mp h

/-- The sum of the full output costs is controlled even when the same word
    has been selected at multiple labels. -/
theorem atReturn_tagged (Y : Fin 2 → Sq I) (W : Fin 2 → D → Sq I)
    (r σ : D → ℝ) (l : Fin 2 → D → ℝ)
    (hy : ∀ i, IsQuantumState (Y i)) (hr : ∀ g, 0 < r g)
    (hs : ∀ g, σ g ∈ Set.Icc (0:ℝ) 1)
    (hw : ∀ i g, ((W i g)ᴴ * W i g).trace = (r g:ℂ))
    (ht : ∀ g, ((W 0 g)ᴴ * W 1 g).trace = (r g:ℂ)*(σ g:ℂ))
    (hz : ∀ i g, (l i g:ℂ) • (W i g * (W i g)ᴴ) ≤ Y i) :
    Exact (atTagged σ (fun i g => r g * l i g / Fintype.card D)) Y := by
  let p (i : Fin 2) (g : D) := r g * l i g / Fintype.card D
  have hn := fun g => (atOverlap_bounds hs g).1
  have hu := fun g => (atOverlap_bounds hs g).2
  refine atReturn_exact (atFrame (atOverlap σ)) (fun i => atLaw (p i)) Y W r σ
    (atFrame_iso _ hn hu) (atFrame_cross _ hn hu) (fun i => atLaw_sum _) hy hr hw ht ?_
  intro i
  refine le_trans (le_of_eq ?_) (atReturn_average (Y i)
    (fun g => (l i g:ℂ) • (W i g * (W i g)ᴴ)) (hz i))
  apply Finset.sum_congr rfl
  intro g _
  change (((p i g / r g:ℝ):ℂ) • _) = _
  rw [smul_smul]
  have he : p i g / r g = (Fintype.card D:ℝ)⁻¹ * l i g := by
    unfold p
    rw [div_right_comm, mul_div_cancel_left₀ _ (hr g).ne',div_eq_mul_inv,mul_comm]
  rw [he,Complex.ofReal_mul,Complex.ofReal_inv,Complex.ofReal_natCast]

variable {J : Type} {Y : Fin 2 → Sq I} {W : Fin 2 → J → Sq I}
    {r σ : J → ℝ} {l : Fin 2 → J → ℝ}

structure AtReturnData (Y : Fin 2 → Sq I) (W : Fin 2 → J → Sq I)
    (r σ : J → ℝ) (l : Fin 2 → J → ℝ) : Prop where
  hy : ∀ i, IsQuantumState (Y i)
  hr : ∀ g, 0 < r g
  hs : ∀ g, σ g ∈ Set.Icc (0:ℝ) 1
  hl : ∀ i g, 0 ≤ l i g
  hw : ∀ i g, ((W i g)ᴴ * W i g).trace = (r g:ℂ)
  ht : ∀ g, ((W 0 g)ᴴ * W 1 g).trace = (r g:ℂ)*(σ g:ℂ)
  hz : ∀ i g, (l i g:ℂ) • (W i g * (W i g)ᴴ) ≤ Y i

omit [DecidableEq I] [Nonempty I] in
theorem AtReturnData.cost (h : AtReturnData Y W r σ l) (i : Fin 2) (g : J) :
    r g * l i g ≤ 1 := atReturn_cost (h.hy i) (h.hw i g) (h.hz i g)

theorem AtReturnData.tagged {W : Fin 2 → D → Sq I} {r σ : D → ℝ} {l : Fin 2 → D → ℝ}
    (h : AtReturnData Y W r σ l) :
    let p := fun i g => r g*l i g / Fintype.card D
    (∀ i g, 0 ≤ p i g) ∧ (∀ i, ∑ g, p i g ≤ 1) ∧ Exact (atTagged σ p) Y := by
  exact ⟨fun i g => div_nonneg (mul_nonneg (h.hr g).le (h.hl i g)) (Nat.cast_nonneg _),
    fun i => atMass (h.cost i),atReturn_tagged Y W r σ l h.hy h.hr h.hs h.hw h.ht h.hz⟩

end QuantumCommon
