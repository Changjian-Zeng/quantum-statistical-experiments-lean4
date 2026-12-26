import RecoveryMap
import CenterPower

noncomputable section
namespace RegularBridge
open Matrix QuantumCommon QCert BlockDiagMemory WindowBridge Real
open scoped MatrixOrder ComplexOrder
set_option maxHeartbeats 1800000

variable {I F E : Type} [Fintype I] [DecidableEq I] [Fintype F] [DecidableEq F] [Fintype E]
    {W : E → Matrix I F ℂ} {H M : Sq I} {Q : Sq F}

theorem mass_herm (hp : M.PosDef) (s : ℝ) : (massPower M s).IsHermitian := by
  obtain ⟨A,m,p,hm,e⟩ := mass_spectrum hp
  rw [← e,mass_power p hm, Matrix.IsHermitian]
  simp only [binEval,conjTranspose_sum,conjTranspose_smul,star_trivial,p.herm]

theorem mass_normal (hp : M.PosDef) :
    massPower M (-1/2) * M * massPower M (-1/2) = 1 := by
  obtain ⟨A,m,p,hm,e⟩ := mass_spectrum hp
  rw [← e,mass_power p hm,spectral_mul p,spectral_mul p]
  have k (i : I) : m i ^ ((-1:ℝ)/2) * m i * m i ^ ((-1:ℝ)/2) = 1 := by
    rw [← rpow_add_one (hm i).ne',← rpow_add (hm i),
      show (-1:ℝ)/2+1+-1/2 = 0 by ring,rpow_zero]
  simpa only [binEval,k,one_smul] using p.total

theorem mass_commute (hp : M.PosDef) (hc : M*H = H*M) (s : ℝ) :
    massPower M s * H = H * massPower M s := by
  obtain ⟨A,m,p,hm,e⟩ := mass_spectrum hp
  rw [← e] at hc ⊢
  rw [mass_power p hm]
  exact (eval_intertwine p p hc.symm (fun t => t ^ s)).symm

def columnShrink (W : E → Matrix I F ℂ) (hp : (∑ j, W j * (W j)ᴴ).PosDef) :
    CPTPMap I F :=
  kraus_channel (fun j => (W j)ᴴ * massPower (∑ k, W k * (W k)ᴴ) (-1/2))
    (compress_normal (mass_herm hp _) (mass_normal hp))

theorem shrink_read_of (hp : (∑ j, W j * (W j)ᴴ).PosDef)
    (inter : ∀ j, W j * Q = H * W j)
    (hc : (∑ j, W j * (W j)ᴴ) * H = H * (∑ j, W j * (W j)ᴴ)) :
    meanDualApply (columnShrink W hp) Q = H := by
  let B := massPower (∑ j, W j * (W j)ᴴ) (-1/2)
  have e : ∑ j, W j * Q * (W j)ᴴ = H * (∑ j, W j * (W j)ᴴ) := by
    simp only [inter,Matrix.mul_assoc,Matrix.mul_sum]
  calc
    _ = B * (∑ j, W j * Q * (W j)ᴴ) * B := by
      rw [columnShrink,regular_dual,Matrix.mul_sum,Matrix.sum_mul]
      simp only [B,conjTranspose_mul,conjTranspose_conjTranspose,(mass_herm hp _).eq,
        Matrix.mul_assoc]
    _ = H := by
      rw [e,← Matrix.mul_assoc,show B*H = H*B from mass_commute hp hc _,
        Matrix.mul_assoc,Matrix.mul_assoc H,← Matrix.mul_assoc B,
        show B * (∑ j, W j * (W j)ᴴ) * B = 1 from mass_normal hp,Matrix.mul_one]

theorem shrink_read (_hr : ∑ j, (W j)ᴴ * W j = 1) (hp : (∑ j, W j * (W j)ᴴ).PosDef)
    (inter : ∀ j, W j * Q = H * W j)
    (hc : (∑ j, W j * (W j)ᴴ) * H = H * (∑ j, W j * (W j)ᴴ)) :
    meanDualApply (columnShrink W hp) Q = H :=
  shrink_read_of hp inter hc

theorem recover_read (hr : ∑ j, (W j)ᴴ * W j = 1)
    (inter : ∀ j, W j * Q = H * W j) :
    meanDualApply (kraus_channel W hr) H = Q := by
  rw [regular_dual]
  calc
    _ = ∑ j, ((W j)ᴴ * W j) * Q := by
      simp only [Matrix.mul_assoc,inter]
    _ = Q := by rw [← Matrix.sum_mul,hr,Matrix.one_mul]

omit [DecidableEq I] in
theorem column_trace (hr : ∑ j, (W j)ᴴ * W j = 1) :
    (∑ j, W j * (W j)ᴴ).trace.re = Fintype.card F := by
  rw [Matrix.trace_sum]
  simp_rw [Matrix.trace_mul_comm (W _)]
  rw [← Matrix.trace_sum,hr,trace_one,Complex.natCast_re]

end RegularBridge
#print axioms RegularBridge.mass_herm
#print axioms RegularBridge.mass_normal
#print axioms RegularBridge.mass_commute
#print axioms RegularBridge.columnShrink
#print axioms RegularBridge.shrink_read_of
#print axioms RegularBridge.shrink_read
#print axioms RegularBridge.recover_read
#print axioms RegularBridge.column_trace
