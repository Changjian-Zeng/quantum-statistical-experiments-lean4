import SlopeTransfer

noncomputable section
namespace FlagSlopes
open Real Matrix QuantumFlags
open scoped ComplexOrder MatrixOrder Kronecker
set_option maxHeartbeats 1350000

variable {I O : Type} [Fintype I] [DecidableEq I] [Fintype O]
  {X Y : Matrix I I ℂ} {U V : Matrix O O ℂ}

namespace Instrument
variable (m : Instrument I O)

def face (Y : Matrix I I ℂ) (V : Matrix O O ℂ) : Prop :=
  ∀ j v, V *ᵥ v = 0 → Y *ᵥ ((m.K j)ᴴ *ᵥ v) = 0

theorem kernel_iff (hy : Y.PosSemidef) (t : ℝ) (v : O → ℂ) :
    m.shifted Y t *ᵥ v = 0 ↔ ∀ j, Y *ᵥ ((m.K j)ᴴ *ᵥ v) = 0 := by
  constructor
  · intro h j
    have k := congrArg (fun w => star v ⬝ᵥ w) h
    simp only [shifted,sum_mulVec,smul_mulVec,dotProduct_sum,dotProduct_smul,dotProduct_zero] at k
    have p (i : m.J) (_ : i ∈ Finset.univ) :
        0 ≤ exp (t*m.move i) • (star v ⬝ᵥ (m.branch Y i) *ᵥ v) :=
      smul_nonneg (exp_pos _).le ((hy.mul_mul_conjTranspose_same _).dotProduct_mulVec_nonneg v)
    have q := (Finset.sum_eq_zero_iff_of_nonneg p).mp k j (Finset.mem_univ _)
    have z := (smul_eq_zero.mp q).resolve_left (exp_pos _).ne'
    apply hy.dotProduct_mulVec_zero_iff.mp
    simpa only [branch,star_mulVec,conjTranspose_conjTranspose,dotProduct_mulVec,vecMul_vecMul]
      using z
  intro h
  rw [shifted,sum_mulVec]
  exact Finset.sum_eq_zero fun j _ => by
    rw [smul_mulVec,branch,← mulVec_mulVec,← mulVec_mulVec,h j,mulVec_zero,smul_zero]

theorem face_of_shift (hy : Y.PosSemidef) {t : ℝ} (h : m.shifted Y t = V) :
    m.face Y V :=
  fun j v hv => (m.kernel_iff hy t v).mp (h.symm ▸ hv) j

end Instrument

theorem Test.kernel (hx : X.PosSemidef) (hy : Y.PosSemidef) {s : ℝ}
    (h : Test X Y U V s) (ker : ∀ v, X *ᵥ v = 0 → Y *ᵥ v = 0) :
    ∀ v, U *ᵥ v = 0 → V *ᵥ v = 0 := by
  obtain ⟨m,rfl,rfl,_⟩ := h
  exact fun v hv => (m.kernel_iff hy _ v).mpr fun j =>
    ker _ ((m.kernel_iff hx _ v).mp hv j)

end FlagSlopes
