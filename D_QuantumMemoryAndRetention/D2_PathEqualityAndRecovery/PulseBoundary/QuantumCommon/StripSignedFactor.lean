import QuantumCommon.StripSourceKernel
import QuantumCommon.StripSignedLaws

noncomputable section
namespace QuantumCommon
open Real

def stripSignedSquare (c s x y : ℝ) := phaseDeficit c s x y * phaseOffset c s x y

def stripSignedFactor (c s x y : ℝ) :=
  let A := stripSignedA c s x y
  let B := stripSignedB c s x y
  let C := stripSignedC c s x y
  let D := stripSignedD c s x
  let T := stripSignedSquare c s x y
  (stripKernel (T/A^2)/A - s^3*stripKernel (s^2*T/B^2)/B +
    c^3*stripKernel (c^2*T/C^2)/C)/(2*c*s*D)

theorem strip_signed_factor_pos {c s x y η : ℝ} (hc : 0 < c) (hs : 0 < s)
    (hu : c^2+s^2=1) (hη : 0 < η) (hp : (x,y) ∈ phaseRegion c s η)
    (hzero : phaseDeficit c s x y = 0) :
    0 < stripSignedFactor c s x y := by
  obtain ⟨hD,ht,hA,hB,hC,_⟩ := strip_signed_laws hc hs hu hη hp
  have ha := ht.trans_lt hA
  have hb := (mul_nonneg hs.le ht).trans_lt hB
  have hd := (mul_nonneg hc.le ht).trans_lt hC
  dsimp only [stripSignedFactor,stripSignedSquare]
  simp only [hzero, zero_mul, mul_zero, zero_div, strip_kernel_value]
  apply div_pos _ (by positivity)
  apply add_pos _ (by positivity)
  apply sub_pos.mpr
  rw [div_lt_div_iff₀ hb ha]
  have hs' : s^3 ≤ s := by
    rw [pow_succ]
    exact mul_le_of_le_one_left hs.le (by linarith only [hu,sq_nonneg c])
  have ht' := (mul_le_mul_of_nonneg_right hs' ha.le).trans_lt
    (show s*stripSignedA c s x y < stripSignedB c s x y from
      lt_add_of_pos_left _ (mul_pos hc hD))
  linarith only [ht']

end QuantumCommon
