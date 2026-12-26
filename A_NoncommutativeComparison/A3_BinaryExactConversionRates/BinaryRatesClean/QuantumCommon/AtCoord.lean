import QuantumCommon.AtAngleSwap
import QuantumCommon.AtReturnCompare
noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory QCert Real
open scoped ComplexOrder MatrixOrder Kronecker
set_option maxHeartbeats 2000000

variable {I D : Type} [Fintype I] [Fintype D] {P Q E : Sq I} {t : ℝ}

theorem AtAngle.partial (h : AtAngle P Q E t) :
    atAngleU E Q t * (atAngleU E Q t)ᴴ * atAngleU E Q t = atAngleU E Q t := by
  rw [h.UU,h.EU]

theorem AtAngle.mass_id (h : AtAngle P Q E t) :
    ((atAngleU E Q t)ᴴ * atAngleU E Q t).trace = (E.trace.re:ℂ) :=
  h.trF.trans h.Etrace

def atWeight (a : Fin 2 → D → ℝ) (c : D → ℝ) (u v : ℝ) (g : D) :=
  (a 0 g)^(u/2)*(a 1 g)^(v/2)*c g

def atEntry (F : D → Sq I) (a : Fin 2 → D → ℝ) (c : D → ℝ) (u v : ℝ) (g : D) :=
  atScore ((F g).trace.re*a 0 g) ((F g).trace.re*a 1 g) (c g) u v

variable {Z s : Fin 2 → Sq I} {B : Fin 2 → D → Sq I}
    {F : D → Sq I} {a : Fin 2 → D → ℝ} {c : D → ℝ}

theorem AtAngleTags.weight_pos (h : AtAngleTags Z s B F a c) (u v : ℝ) (g : D) :
    0 < atWeight a c u v g :=
  mul_pos (mul_pos (rpow_pos_of_pos (h.hpos 0 g) _) (rpow_pos_of_pos (h.hpos 1 g) _)) (h.ha g).pos

theorem AtAngleTags.entry (h : AtAngleTags Z s B F a c) (u v : ℝ) (g : D) :
    atWeight a c u v g * (F g).trace.re^((u+v)/2) = exp (-atEntry F a c u v g/2) :=
  atReturn_score (h.ha g).trace_pos (h.hpos 0 g) (h.hpos 1 g) (h.ha g).pos u v

theorem AtAngleTags.entry_nonneg [DecidableEq I] (h : AtAngleTags Z s B F a c)
    (hZ : ∀ i, IsQuantumState (Z i)) {u v : ℝ}
    (hu : 0 ≤ u) (hv : 0 ≤ v) (g : D) : 0 ≤ atEntry F a c u v g := by
  have hl (i : Fin 2) := log_nonpos (h.mass hZ i g).1.le (h.mass hZ i g).2
  have he := log_nonpos (h.cos g).1.le (h.cos g).2
  unfold atEntry atScore
  linarith only [he,mul_nonpos_of_nonneg_of_nonpos hu (hl 0),mul_nonpos_of_nonneg_of_nonpos hv (hl 1)]

end QuantumCommon
