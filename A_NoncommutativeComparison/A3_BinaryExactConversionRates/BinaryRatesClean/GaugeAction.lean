import JointGauge

noncomputable section
namespace JointGrid
open RegularBridge WindowBridge Matrix QuantumCommon QCert Real
open scoped MatrixOrder ComplexOrder
set_option maxHeartbeats 1400000

variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    {H : Sq I} {B : Sq J} {P : Matrix J I ℂ} {s p : ℝ}

theorem mass_intertwine (hh : H.PosSemidef) (hb : B.PosSemidef)
    (e : P * H = B * P) (p : ℝ) :
    P * massPower H p = massPower B p * P := by
  obtain ⟨A,a,ra,_,ha,h⟩ := unit_spectrum hh
  obtain ⟨C,c,rc,_,hc,b⟩ := unit_spectrum hb
  rw [← h,← b] at e ⊢
  rw [mass_eval ra ha,mass_eval rc hc]
  exact eval_intertwine rc ra e (fun u => u ^ p)

theorem mass_step_pos (hh : H.PosSemidef) (hp : 0 < p) :
    H * massPower H (p-1) = massPower H p := by
  obtain ⟨A,a,r,_,ha,e⟩ := unit_spectrum hh
  rw [← e,mass_eval r ha,mass_eval r ha,spectral_mul r]
  congr 1
  funext i
  rcases (ha i).eq_or_lt with z|z
  · rw [← z,zero_mul,zero_rpow hp.ne']
  · rw [rpow_sub_one z.ne',mul_div_cancel₀ _ z.ne']

theorem mass_iso (hp : Pᴴ * P = 1) (hh : H.PosSemidef) (pp : 0 < p) :
    massPower (P * H * Pᴴ) p = P * massPower H p * Pᴴ := by
  have k := hh.mul_mul_conjTranspose_same P
  have e : Pᴴ * (P * H * Pᴴ) = H * Pᴴ := by
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc,hp,Matrix.one_mul]
  rw [← mass_step_pos k pp,Matrix.mul_assoc _ Pᴴ, mass_intertwine k hh e,← mass_step_pos hh pp]
  simp only [Matrix.mul_assoc]

theorem gauge_iso (hp : Pᴴ*P = 1) (hh : H.PosSemidef) (hu : s < 1) :
    gauge s (P*H*Pᴴ) = gauge s H := by
  rw [gauge,gauge,mass_iso hp hh (inv_pos.mpr (sub_pos.mpr hu)),
    Matrix.trace_mul_cycle,hp,Matrix.one_mul]

theorem gauge_scale {c : ℝ} (hc : 0 ≤ c) (hh : H.PosSemidef) (hu : s < 1) :
    gauge s (c • H) = c * gauge s H := by
  obtain ⟨A,a,r,t,ha,e⟩ := unit_spectrum hh
  have eq : c • binEval A a = binEval A (fun i => c*a i) := by
    simp only [binEval,Finset.smul_sum,mul_smul]
  rw [← e,eq,gauge_eval r t (fun i => mul_nonneg hc (ha i)),gauge_eval r t ha]
  let p := (1-s)⁻¹
  have hp : 0 < p := inv_pos.mpr (sub_pos.mpr hu)
  have hn : 0 ≤ ∑ i, (a i)^p := Finset.sum_nonneg fun i _ => rpow_nonneg (ha i) p
  unfold momentSize
  have ev (i : I) : (c*a i)^((1-s)⁻¹) = c^((1-s)⁻¹) * (a i)^((1-s)⁻¹) :=
    mul_rpow hc (ha i)
  simp only [ev,← Finset.mul_sum]
  rw [mul_rpow (rpow_nonneg hc _) hn,one_div,← rpow_mul hc,mul_inv_cancel₀ hp.ne',rpow_one]

end JointGrid
#print axioms JointGrid.mass_intertwine
#print axioms JointGrid.mass_step_pos
#print axioms JointGrid.mass_iso
#print axioms JointGrid.gauge_iso
#print axioms JointGrid.gauge_scale
