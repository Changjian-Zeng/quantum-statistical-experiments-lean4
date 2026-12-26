import QuantumCommon.AtAngleTensor
import QuantumCommon.AtForwardSpectrum
noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory QCert
open scoped MatrixOrder ComplexOrder
set_option maxHeartbeats 1800000

variable {I D : Type} [Fintype I] [Fintype D] {Z s : Fin 2 → Sq I}
  {P : Fin 2 → D → Sq I} {E : D → Sq I} {v : Fin 2 → D → ℝ} {c : D → ℝ}

theorem AtAngleTags.mass [DecidableEq I] (h : AtAngleTags Z s P E v c)
    (hZ : ∀ i, IsQuantumState (Z i)) (i : Fin 2) (g : D) :
    (E g).trace.re * v i g ∈ Set.Ioc (0:ℝ) 1 :=
  ⟨mul_pos (h.ha g).trace_pos (h.hpos i g), (atForward_mass hZ h.ha h.hv i g).2⟩

theorem AtAngleTags.cos (h : AtAngleTags Z s P E v c) (g : D) :
    c g ∈ Set.Ioc (0:ℝ) 1 := ⟨(h.ha g).pos, (h.ha g).le_one⟩

end QuantumCommon
