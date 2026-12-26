import QuantumCommon.PulseReturnBaseline
import QuantumCommon.PulseReturnMean

noncomputable section
namespace QuantumCommon
open Matrix NormedSpace Filter Topology
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator

variable {ι κ I : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {P : I → Matrix ι ι ℂ} {Q : I → Matrix κ κ ℂ}
    {Ω : Set ℂ} {A : ℂ → PulseSpace ι κ}

theorem pulse_path (a : I) (hp : ∀ i,(P i).PosDef) (hq : ∀ i,(Q i).PosDef)
    (hg : ∀ i, i ≠ a → ∃ u r, pulseGood Ω A u r
      (pulseMean (P a) (P i) r,pulseMean (Q a) (Q i) r)) :
    pulsePresented Ω (CFC.log (P a),CFC.log (Q a))
      (pulseBaseline (CFC.log (P a),CFC.log (Q a)) A) P Q := by
  apply (pulse_presented _ _ a hp hq).mpr
  intro i
  by_cases hi : i = a
  · left
    exact ⟨congrArg P hi,congrArg Q hi⟩
  right
  obtain ⟨u,r,hr⟩ := hg i hi
  have hh : star (CFC.log (P a),CFC.log (Q a)) = (CFC.log (P a),CFC.log (Q a)) :=
    Prod.ext (IsSelfAdjoint.log (a := P a)) (IsSelfAdjoint.log (a := Q a))
  apply pulse_baseline_edge (u:=u) (r:=r) hh
  rw [pulse_row_pair]
  rw [pulse_mean (hp a) (hp i),pulse_mean (hq a) (hq i)] at hr
  exact hr

end QuantumCommon
