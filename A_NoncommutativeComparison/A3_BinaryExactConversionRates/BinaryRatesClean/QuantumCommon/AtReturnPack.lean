import QuantumCommon.AtAnglePack
import QuantumCommon.AtReturnWords

noncomputable section
namespace QuantumCommon
open Matrix QCert BlockDiagMemory
open scoped ComplexOrder MatrixOrder
set_option maxHeartbeats 2000000

variable {I J : Type} [Fintype I] [Fintype J]
    {Z s : Fin 2 → Sq I} {P : Fin 2 → J → Sq I}
    {E : J → Sq I} {v : Fin 2 → J → ℝ} {c : J → ℝ}

theorem AtAngleTags.returnData (h : AtAngleTags Z s P E v c)
    (hZ : ∀ i, IsQuantumState (Z i)) :
    AtReturnData Z (atReturnAngle E (P 1) c) (fun g => (E g).trace.re) c v :=
  atReturn_angle Z (P 0) (P 1) E c v hZ h.ha (fun i g => (h.hpos i g).le)
    (h.hweight 0) (h.hweight 1)

theorem AtAngleTags.returnWords [DecidableEq I] [Nonempty I]
    {D : Type} [Fintype D] [DecidableEq D] [Nonempty D] {k : ℕ}
    (h : AtAngleTags Z s P E v c) (hZ : ∀ i, IsQuantumState (Z i))
    (f : D → Fin k → J) :
    let t := fun g => ∏ j, c (f g j)
    let q := fun i g => (∏ j, (E (f g j)).trace.re * v i (f g j)) / Fintype.card D
    (∀ g, t g ∈ Set.Icc (0:ℝ) 1) ∧ (∀ i g, 0 ≤ q i g) ∧
      (∀ i, ∑ g, q i g ≤ 1) ∧ Exact (atTagged t q) (fcBlock Z k) :=
  atReturn_words (h.returnData hZ) f

end QuantumCommon
