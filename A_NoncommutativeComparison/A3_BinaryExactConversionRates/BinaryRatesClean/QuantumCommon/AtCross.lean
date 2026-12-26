import QuantumCommon.AtCoord
import QuantumCommon.AtAnglePair
import QuantumCommon.AtForwardSum
import QuantumCommon.AtReturnBand
noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory QCert Real
open scoped ComplexOrder MatrixOrder Kronecker
set_option maxHeartbeats 2000000

variable {I D J : Type} [Fintype I] [DecidableEq I] [Fintype D] [Fintype J]
    {Z : Fin 2 → Sq I} {n m : ℕ}
    {s : Fin 2 → Sq (Fin n → I)} {P : Fin 2 → D → Sq (Fin n → I)}
    {E : D → Sq (Fin n → I)} {a : Fin 2 → D → ℝ} {c : D → ℝ}
    {t : Fin 2 → Sq (Fin m → I)} {Q : Fin 2 → J → Sq (Fin m → I)}
    {F : J → Sq (Fin m → I)} {b : Fin 2 → J → ℝ} {d : J → ℝ}

theorem atCross [Nonempty J] (hZ : ∀ i, IsQuantumState (Z i))
    (h : AtAngleTags (fcBlock Z n) s P E a c) (k : AtAngleTags (fcBlock Z m) t Q F b d)
    {u v : ℝ} (hu : u ∈ Set.Icc (0:ℝ) 1) (hv : v ∈ Set.Icc (0:ℝ) 1)
    (hn : 0 < n) (g : D) :
    ∃ j, atEntry F b d u v j ≤ (m:ℝ)/n*atEntry E a c u v g + 2*log (Fintype.card J) := by
  classical
  have hs : (u+v)/2 ∈ Set.Icc (0:ℝ) 1 := by
    constructor <;> linarith [hu.1,hu.2,hv.1,hv.2]
  refine atReturn_compare hn (h.ha g).trace_pos (h.weight_pos u v g)
    (fun j => (k.ha j).trace_pos) (k.weight_pos u v) hs (h.entry u v g) (k.entry u v) ?_
  obtain ⟨e,he⟩ := atAngle_swap hZ n m u v
  obtain ⟨U,hU,htr,hval⟩ := atAngle_pair (h.ha g).partial (h.ha g).mass_id
    (h.read (fcBlock_state hZ n) u v g) e _ he
  rw [k.expand (fcBlock_state hZ m) u v] at hval
  have hout := atForward_sum hU (fun j => (k.ha j).partial) (fun j => (k.ha j).mass_id)
    (k.weight_pos u v)
  unfold atWeight at hout
  rw [hval,htr,Complex.norm_real] at hout
  have hpos := pow_nonneg (mul_pos (h.ha g).trace_pos (h.weight_pos u v g)).le m
  unfold atWeight at hpos
  rw [Real.norm_of_nonneg hpos] at hout
  exact hout

theorem atRead_exists (hZ : ∀ i, IsQuantumState (Z i)) (hz : Z 0 * Z 1 ≠ 0) :
    ∃ X, AtRead Z X := by
  classical
  choose A fa na S B G w z htag hcard using atAngle_tensor_tags hZ hz
  obtain ⟨X,hX⟩ := atReturn_band (D := A) (fun n _ => na n)
    (fun n i g => (G n g).trace.re * w n i g) z
    (fun _ _ hu hv n m hn _ g => atCross hZ (htag n) (htag m) hu hv hn g)
  exact ⟨X,fun n hn => ⟨A n,fa n,na n,S n,B n,G n,w n,z n,htag n,hcard n,hX n hn⟩⟩

end QuantumCommon
