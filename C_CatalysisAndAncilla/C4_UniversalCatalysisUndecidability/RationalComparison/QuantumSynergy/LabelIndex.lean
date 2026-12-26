import MultiHypCatalysis.SixHypUndecidability

namespace QuantumSynergy
open MultiHypCatalysis Matrix

def labelIndex (s : ℕ) : Fin (144*s+10) → Sigma (BlockSpace s) :=
  (sixBlockEquiv s).symm

theorem labelIndex_eq (s : ℕ) : labelIndex s = (sixBlockEquiv s).symm := rfl

def widthCode (s : ℕ) (i : Fin 6) : ℕ :=
  if i = 0 ∨ i = 5 then 1 else 36*s+2

theorem widthCode_eq (s : ℕ) (i : Fin 6) : widthCode s i = blockDim s i := by
  fin_cases i <;> simp [widthCode,blockDim,BlockSpace, SlotIdx, Fintype.card_congr (slotIdxEquiv s)]

def projCode (s : ℕ) (i : Fin 6) :
    Matrix (Fin (144*s+10)) (Fin (144*s+10)) ℚ :=
  Matrix.diagonal fun x => if (labelIndex s x).1 = i then 1 else 0

theorem projCode_correct (s : ℕ) (i : Fin 6) :
    (projCode s i).map (fun x => (x:ℂ)) = sixBlockProj s i := by
  ext a b
  simp only [projCode, Matrix.map_apply, Matrix.diagonal_apply, labelIndex, sixBlockProj]
  by_cases h : a = b
  · subst b
    by_cases e : ((sixBlockEquiv s).symm a).1 = i <;> simp [e]
  · simp [h]

end QuantumSynergy
