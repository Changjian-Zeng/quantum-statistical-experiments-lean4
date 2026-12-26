import QuantumSpectral.RegTranslateTrial

noncomputable section
namespace QuantumSpectral
open Set Matrix ZeroInterDuality
open scoped MatrixOrder ComplexOrder
variable {d : ℕ} {D X Y S : Space d}


variable {M : Space d} {n : ℕ} {h : ℝ}


theorem reg_power_zero (px : X.PosDef) : matPosRpow X 0 = 1 :=
  px.isUnit.mul_right_cancel
    (by rw [Matrix.one_mul]; exact supportProj_mul_self_psd (moment_isPSD px.posSemidef))

theorem reg_arc_zero (px : X.PosDef) (py : Y.PosDef) : relativeArc X Y 0 = X := by
  rw [relativeArc,powerArc,reg_power_zero (reg_pd_tilt px py),Matrix.mul_one,
    (isPSD_matPosRpow px.isHermitian _).1.eq,matPosRpow_mul_matPosRpow px.isHermitian,
    add_halves,matPosRpow_one_eq_self (moment_isPSD px.posSemidef)]

theorem reg_arc_one (px : X.PosDef) (py : Y.PosDef) : relativeArc X Y 1 = Y := by
  rw [relativeArc,powerArc,matPosRpow_one_eq_self (moment_isPSD (reg_pd_tilt px py).posSemidef),
    (isPSD_matPosRpow px.isHermitian _).1.eq]
  exact supported_recover px.posSemidef py.posSemidef (by rw [reg_power_zero px,Matrix.one_mul]) 1

theorem reg_arc_swap (px : X.PosDef) (py : Y.PosDef) (h : ℝ) :
    relativeArc X Y h = relativeArc Y X (1-h) := by
  rw [reg_sum_formula px py,reg_sum_formula py px,add_comm Y X,sub_sub_cancel]
  let S := X+Y
  let D := tilt S X 1
  let E := tilt S Y 1
  have p := px.add py
  have hd : D.IsHermitian := (reg_pd_tilt p px).isHermitian
  have he : E.IsHermitian := (reg_pd_tilt p py).isHermitian
  have k : D+E=1 := by
    unfold D E tilt
    rw [← Matrix.add_mul,← Matrix.mul_add]
    exact reg_tilt_id p
  have c : E * D = D * E := by
    rw [show E = 1-D from eq_sub_of_add_eq' k,Matrix.sub_mul,Matrix.mul_sub,Matrix.one_mul,Matrix.mul_one]
  have u := meet_pair_intertwine he he c h
  have v := meet_pair_intertwine hd hd u.symm (1-h)
  exact congrArg (fun W => matPosRpow S (1/2) * W * matPosRpow S (1/2)) v

end QuantumSpectral
#print axioms QuantumSpectral.reg_power_zero
#print axioms QuantumSpectral.reg_arc_zero
#print axioms QuantumSpectral.reg_arc_one
#print axioms QuantumSpectral.reg_arc_swap

