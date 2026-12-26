import PowerBlocks

noncomputable section
namespace JointLift
open Matrix QuantumCommon QCert RegularBridge WindowBridge JointGrid Real
open scoped MatrixOrder ComplexOrder

variable {D : Type} [Fintype D] [DecidableEq D] {s : ℝ}

theorem trace_power_le {H : Sq D} (hp : H.PosSemidef) (hu : s < 1) :
    H.trace.re ≤ (Fintype.card D : ℝ) * (powSum s H) ^ (1-s) := by
  obtain ⟨P,v,p,t,hv,e⟩ := unit_spectrum hp
  have a (i : D) : v i ≤ (powSum s H) ^ (1-s) := by
    have b : v i ^ ((1-s)⁻¹) ≤ powSum s H := by
      rw [powSum, ← e, mass_eval p hv, eval_unit_trace t]
      exact Finset.single_le_sum (fun j _ => rpow_nonneg (hv j) _) (Finset.mem_univ i)
    have q := rpow_le_rpow (rpow_nonneg (hv i) _) b (sub_pos.mpr hu).le
    rwa [← rpow_mul (hv i), inv_mul_cancel₀ (sub_pos.mpr hu).ne', rpow_one] at q
  have h := Finset.sum_le_sum (s := Finset.univ) (fun i _ => a i)
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h
  rwa [← eval_unit_trace t v, e] at h

end JointLift

#print axioms JointLift.trace_power_le
