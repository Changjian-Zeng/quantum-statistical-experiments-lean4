import AngleReturn

noncomputable section
namespace AngleExtension
open Matrix QuantumFlags FlagSlopes FlagCompletion FlagAngles FlagMixture FlagPowers Real
open scoped ComplexOrder MatrixOrder Kronecker
set_option maxHeartbeats 1750000

variable {I O : Type} [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O]
  {X Y : Matrix I I ℂ} {S T U V G H : Matrix O O ℂ} {s C : ℝ}

/-- For every perturbed target, the same finite trace-preserving instrument
satisfies both column inequalities at the specified slope. -/
theorem of_comparison (hx : X.PosSemidef) (hy : Y.PosSemidef) (e : ¬ Nested X Y)
    (tx : X.trace = 1) (ty : Y.trace = 1)
    (hu : U.PosSemidef) (hv : V.PosSemidef) (tv : V.trace = 1)
    (cmp : Comparison X Y U V) (d : ℝ) (hd : 0 < d) (hd' : d < 1)
    (C : ℝ) (hc : 1 < C) (s : ℝ) (p : 0 ≤ s) (q : s ≤ 1) :
    Nonempty (Estimate X Y (blend d U V) V s C) := by
  obtain ⟨S,G,f⟩ := factor_blend hu hv hd hd'
  obtain ⟨T,H,g⟩ := factor_exists hv (A := V) (d := 1) (by rw [one_smul])
  obtain ⟨u⟩ := comparison_plan hx hy (cross_pair e).1 tx ty hu hv tv cmp hd hd' f g p q hc
  have a := u.estimate
  rwa [f.state,g.state] at a

theorem of_no_witness (hx : X.PosSemidef) (hy : Y.PosSemidef) (e : ¬ Nested X Y)
    (tx : X.trace = 1) (ty : Y.trace = 1)
    (hu : U.PosSemidef) (hv : V.PosSemidef) (tv : V.trace = 1)
    (h : NoWitness X Y U V) (d : ℝ) (hd : 0 < d) (hd' : d < 1)
    (C : ℝ) (hc : 1 < C) (s : ℝ) (p : 0 ≤ s) (q : s ≤ 1) :
    Nonempty (Estimate X Y (blend d U V) V s C) :=
  of_comparison hx hy e tx ty hu hv tv
    (comparison_of_no_witness hx hy (cross_pair e).1 tx ty hu hv tv h) d hd hd' C hc s p q

end AngleExtension
