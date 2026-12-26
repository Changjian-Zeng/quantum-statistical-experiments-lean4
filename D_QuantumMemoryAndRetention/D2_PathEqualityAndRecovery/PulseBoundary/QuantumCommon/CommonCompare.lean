import QuantumCommon.ParallelUpper
import QuantumCommon.ParallelDiagonal
import QuantumCommon.CongruencePair

/-! Classical overlap in simultaneous congruence coordinates. The
vectors used in the decomposition need not be mutually orthogonal. -/
noncomputable section
namespace QuantumCommon
open Matrix QCert
open scoped ComplexOrder
variable {I : Type} [Fintype I] [DecidableEq I]
  {A B V : Sq I} {d : I → ℝ}

def colMass (V : Sq I) (i : I) : ℝ := ((Vᴴ * V) i i).re

theorem colMass_pos (hv : IsUnit V) (i : I) : 0 < colMass V i := by
  have h : (Vᴴ * V).PosDef :=
    Matrix.PosDef.conjTranspose_mul_self V (Matrix.mulVec_injective_iff_isUnit.mpr hv)
  exact (Complex.pos_iff.mp (h.diag_pos (i := i))).1

theorem colMass_sums (ta : A.trace = 1) (tb : B.trace = 1)
    (ha : A = V * Vᴴ) (hb : B = V * diagonal (fun i => (d i : ℂ)) * Vᴴ) :
    (∑ i, colMass V i) = 1 ∧ (∑ i, colMass V i * d i) = 1 := by
  constructor
  · have h := trace_congruence V (fun _ => 1)
    simpa [colMass, ← ha, ta] using h.symm
  · rw [← show (B.trace).re = 1 by rw [tb,Complex.one_re], hb, trace_congruence]
    rfl

private theorem cong_psd (V : Sq I) (f : I → ℝ) (h : ∀ i, 0 ≤ f i) :
    (V * diagonal (fun i => (f i : ℂ)) * Vᴴ).PosSemidef := by
  apply PosSemidef.mul_mul_conjTranspose_same
  rw [posSemidef_diagonal_iff]
  exact fun i => Complex.nonneg_iff.mpr ⟨h i, rfl⟩

private theorem cong_sub (V : Sq I) (f g : I → ℝ) (h : ∀ i, g i ≤ f i) :
    (V * diagonal (fun i => (f i : ℂ)) * Vᴴ -
      V * diagonal (fun i => (g i : ℂ)) * Vᴴ).PosSemidef := by
  rw [← Matrix.sub_mul, ← Matrix.mul_sub, diagonal_sub]
  simpa only [Complex.ofReal_sub, Pi.sub_apply] using
    cong_psd V (fun i => f i - g i) (fun i => sub_nonneg.mpr (h i))

theorem common_compare (ha : A.PosDef) (hb : B.PosDef)
    (hv : IsUnit V) (hd : ∀ i, 0 < d i)
    (ea : A = V * Vᴴ) (eb : B = V * diagonal (fun i => (d i : ℂ)) * Vᴴ) :
    (∑ i, colMass V i * min 1 (d i)) ≤ sSup (commonTraces A B) ∧
    sSup (commonTraces A B) ≤ 2 * (∑ i, colMass V i * min 1 (d i)) := by
  let u := fun i => min 1 (d i)
  let Z := V * diagonal (fun i => (u i : ℂ)) * Vᴴ
  have hz : Z.PosSemidef := cong_psd V u (fun i => le_min zero_le_one (hd i).le)
  have hx : (A - Z).PosSemidef := by
    rw [ea]
    simpa [Z] using cong_sub V (fun _ => 1) u (fun i => min_le_left 1 (d i))
  have hy : (B - Z).PosSemidef := by
    rw [eb]
    exact cong_sub V d u (fun i => min_le_right 1 (d i))
  constructor
  · have hm : Z.trace.re ∈ commonTraces A B := ⟨Z,hz,hx,hy,rfl⟩
    have hbnd : BddAbove (commonTraces A B) := by
      refine ⟨2*((A⁻¹+B⁻¹)⁻¹).trace.re,?_⟩
      rintro _ ⟨W,hw,h₁,h₂,rfl⟩
      exact parallel_trace_upper ha hb hw h₁ h₂
    have h := le_csSup hbnd hm
    rw [show Z.trace.re = _ from trace_congruence V u] at h
    exact h
  · refine (common_trace_sandwich ha hb).2.trans ?_
    rw [parallel_diagonal hv hd ea eb, trace_congruence]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    apply Finset.sum_le_sum
    intro i _
    apply mul_le_mul_of_nonneg_left _ (colMass_pos hv i).le
    have hi := hd i
    apply le_min
    · exact (div_le_iff₀ (by positivity)).mpr (by linarith)
    · exact (div_le_iff₀ (by positivity)).mpr (by nlinarith)

end QuantumCommon
