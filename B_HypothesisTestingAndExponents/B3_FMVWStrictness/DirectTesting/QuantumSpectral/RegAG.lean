import QuantumSpectral.RegAGScalar

noncomputable section
namespace QuantumSpectral
open Matrix ZeroInterDuality Filter Set
open scoped MatrixOrder ComplexOrder Topology
variable {d : ℕ} {X S : Space d}

variable {Y M : Space d} {f : Space d → ℝ}

theorem reg_relative_scale (px : X.PosSemidef) (py : Y.PosSemidef) (r h : ℝ) :
    relativeArc X (Real.exp r • Y) h = Real.exp (h*r) • relativeArc X Y h := by
  have e : tilt X (Real.exp r • Y) 1 = Real.exp r • tilt X Y 1 := by
    rw [tilt,Matrix.mul_smul,Matrix.smul_mul]
    rfl
  rw [relativeArc,e,powerArc,moment_exp_scale (tilt_psd px py 1),
    Matrix.mul_smul,Matrix.smul_mul]
  rfl

theorem reg_ag_trial (px : X.PosDef) (py : Y.PosSemidef) (hh : h ∈ Icc (0:ℝ) 1)
    (hf : Trial d n f) :
    f (relativeArc X Y h) ≤ f X ^ (1-h) * f Y ^ h := by
  have pz : (relativeArc X Y h).PosSemidef :=
    arc_positive _ (tilt_psd px.posSemidef py 1) _
  rcases Nat.eq_zero_or_pos n with hn|hn
  · subst n
    rw [hf.at_zero pz px.posSemidef,hf.at_zero py px.posSemidef,
      ← Real.rpow_add' (hf.nonneg px.posSemidef) (show 1-h+h≠0 by linarith),
      sub_add_cancel,Real.rpow_one]
  apply reg_ag_scalar (hf.nonneg px.posSemidef) (hf.nonneg py) hh
  intro q pq
  let r := Real.log q/n
  have nz : (n:ℝ) ≠ 0 := by positivity
  have nr : (n:ℝ)*r = Real.log q := mul_div_cancel₀ _ nz
  have u := trial_relative hf px (py.smul (Real.exp_pos r).le) hh
  rw [reg_relative_scale px.posSemidef py,hf.exp_scale pz,hf.exp_scale py,nr,Real.exp_log pq,
    mul_left_comm (n:ℝ) h r,nr,mul_comm h,← Real.rpow_def_of_pos pq] at u
  exact u

theorem reg_ag_limit (hh : h ∈ Icc (0:ℝ) 1) (lim : arcLimit X Y M h)
    (hf : Trial d n f) :
    f M ≤ f X ^ (1-h) * f Y ^ h := by
  obtain ⟨u,v,p,q,a,b,k⟩ := lim
  have w := (trial_limit hf (fun i => arc_positive _
    (tilt_psd (p i).posSemidef (q i) 1) _) k).2
  have x := (trial_limit hf (fun i => (p i).posSemidef) a).2.rpow_const
    (Or.inr (sub_nonneg.mpr hh.2))
  have y := (trial_limit hf q b).2.rpow_const (Or.inr hh.1)
  exact le_of_tendsto_of_tendsto' w (x.mul y) (fun i => reg_ag_trial (p i) (q i) hh hf)

end QuantumSpectral

#print axioms QuantumSpectral.reg_relative_scale
#print axioms QuantumSpectral.reg_ag_trial
#print axioms QuantumSpectral.reg_ag_limit
