import QuantumSynergy.SixCodeBlocks
import QuantumSynergy.LabelIndex

/-! Entrywise computation of the six-block Gram matrix over the rationals. -/
namespace QuantumSynergy
open MultiHypCatalysis Matrix

variable {s : ℕ}

def sixCode (g : Fin s → Matrix (Fin 6) (Fin 6) ℚ) (T : Matrix (Fin 6) (Fin 6) ℚ) :
    Matrix (Fin (144*s+10)) (Fin (144*s+10)) ℚ :=
  Matrix.of fun i j =>
    let p := labelIndex s i
    let q := labelIndex s j
    SixBlocks.gram g T p.1 q.1 p.2 q.2

theorem sixCode_correct (g : Fin s → SOGroup 6 ℚ) (T : SOGroup 6 ℚ) :
    (sixCode (fun i => (g i).mat) T.mat).map (fun x => (x : ℂ)) =
      (sixBlockGramReal (fun j => SOGroup.ratToReal (g j)) (SOGroup.ratToReal T)).map
        Complex.ofReal := by
  ext i j
  simp only [Matrix.map_apply, sixCode, Matrix.of_apply, labelIndex_eq]
  let p := (sixBlockEquiv s).symm i
  let q := (sixBlockEquiv s).symm j
  change _ = ((crossGram (fun k => SOGroup.ratToReal (g k)) (SOGroup.ratToReal T)
    p.1 q.1 p.2 q.2 : ℝ) : ℂ)
  rw [← SixBlocks.gram_correct g T p.1 q.1 p.2 q.2]
  norm_cast

end QuantumSynergy
