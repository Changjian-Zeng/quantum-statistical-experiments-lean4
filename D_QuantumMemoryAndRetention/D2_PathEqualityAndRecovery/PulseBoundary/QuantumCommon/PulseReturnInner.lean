import QuantumCommon.PulseReturnEntries

noncomputable section
namespace QuantumCommon
open Matrix Filter Topology

variable {ι κ : Type} [Fintype ι] [Fintype κ] {r : ℕ}

def pulseInner (V W : Fin r → Matrix κ ι ℂ) : ℂ :=
  ∑ i, ∑ j, ∑ k, star (V i j k) * W i j k

theorem pulse_inner_analytic {F : ℂ → Fin r → Matrix κ ι ℂ}
    (V : Fin r → Matrix κ ι ℂ) {a : ℂ}
    (hF : ∀ i j k, AnalyticAt ℂ (fun z => F z i j k) a) :
    AnalyticAt ℂ (fun z => pulseInner V (F z)) a := by
  unfold pulseInner
  apply Finset.analyticAt_fun_sum
  intro i _
  apply Finset.analyticAt_fun_sum
  intro j _
  apply Finset.analyticAt_fun_sum
  intro k _
  exact analyticAt_const.mul (hF i j k)

end QuantumCommon
