import QuantumSpectral.RegCont
import QuantumSpectral.RegCong
import QuantumSpectral.RegKer

noncomputable section
namespace QuantumSpectral
open Matrix ZeroInterDuality Set
open scoped MatrixOrder ComplexOrder
variable {m d n : ℕ} {M B : Space d} {h p : ℝ}

open Filter Topology
variable {X Y : Space d} {S T : Set (Space d)}

def regNorm (S X : Space d) := tilt S X 1 + (1/2 : ℝ) • (1 - supportProj S)

def regCore (X Y : Space d) (t : ℝ) :=
  let S := X + Y
  let W := matPosRpow S (1/2)
  W * (matPosRpow (regNorm S X) (1-t) * matPosRpow (regNorm S Y) t) * W

/-- The endpoint convention retains the whole input including its singular part. -/
def weightedMean (X Y : Space d) (t : ℝ) :=
  if t = 0 then X else if t = 1 then Y else regCore X Y t

def regAdd (X : Space d) (e : ℝ) := X + e • (1:Space d)

theorem reg_add_pd (px : X.PosSemidef) {e : ℝ} (pe : 0 < e) : (regAdd X e).PosDef :=
  Matrix.PosDef.posSemidef_add px (Matrix.PosDef.one.smul pe)

theorem reg_add_lim (X : Space d) {e : ℕ → ℝ} (ze : Tendsto e atTop (𝓝 0)) :
    Tendsto (fun i => regAdd X (e i)) atTop (𝓝 X) := by
  simpa [regAdd] using (tendsto_const_nhds (x := X)).add
    (ze.smul (tendsto_const_nhds (x := (1 : Space d))))

theorem reg_add_sum (X Y : Space d) (e : ℝ) :
    regAdd X e + regAdd Y e = regAdd (X+Y) (2*e) := by
  unfold regAdd
  rw [two_mul,add_smul]
  abel

theorem reg_add_norm (px : X.PosSemidef) (py : Y.PosSemidef) {e : ℕ → ℝ}
    (pe : ∀ i, 0 < e i) (ze : Tendsto e atTop (𝓝 0)) {t : ℝ} (pt : 0 < t) :
    Tendsto (fun i => matPosRpow (tilt (regAdd (X+Y) (2*e i)) (regAdd X (e i)) 1) t)
      atTop (𝓝 (matPosRpow (regNorm (X+Y) X) t)) := by
  have k := reg_tilt_lim px (px.add py) (le_add_of_nonneg_right py.nonneg) pe ze
  have pos (i) := tilt_psd (reg_add_pd (px.add py) (mul_pos (by norm_num : (0:ℝ)<2) (pe i))).posSemidef
    (reg_add_pd px (pe i)).posSemidef 1
  exact reg_power_lim pos (trial_limit (trial_trace d 1) pos k).1 k pt

theorem reg_core_lim (px : X.PosSemidef) (py : Y.PosSemidef) {e : ℕ → ℝ}
    (pe : ∀ i, 0 < e i) (ze : Tendsto e atTop (𝓝 0)) (hh : h ∈ Ioo (0:ℝ) 1) :
    Tendsto (fun i => relativeArc (regAdd X (e i)) (regAdd Y (e i)) h)
      atTop (𝓝 (regCore X Y h)) := by
  have a := reg_add_norm px py pe ze (sub_pos.mpr hh.2)
  have b := reg_add_norm py px pe ze hh.1
  rw [add_comm Y X] at b
  have z : Tendsto (fun i => 2 * e i) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := (2:ℝ))).mul ze
  have s := reg_power_lim (fun i =>
    (reg_add_pd (px.add py) (mul_pos (by norm_num : (0:ℝ)<2) (pe i))).posSemidef)
    (px.add py) (reg_add_lim _ z) (by norm_num : (0:ℝ)<1/2)
  refine ((s.mul (a.mul b)).mul s).congr fun i => ?_
  rw [reg_sum_formula (reg_add_pd px (pe i)) (reg_add_pd py (pe i)),reg_add_sum]

end QuantumSpectral

#print axioms QuantumSpectral.regNorm
#print axioms QuantumSpectral.regCore
#print axioms QuantumSpectral.weightedMean
#print axioms QuantumSpectral.regAdd
#print axioms QuantumSpectral.reg_add_pd
#print axioms QuantumSpectral.reg_add_lim
#print axioms QuantumSpectral.reg_add_sum
#print axioms QuantumSpectral.reg_add_norm
#print axioms QuantumSpectral.reg_core_lim
