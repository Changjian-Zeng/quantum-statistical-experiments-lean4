import QuantumSynergy.Assembly
import QuantumSynergy.GramSearch

namespace QuantumSynergy
open Matrix

abbrev CodeMat (r c : ℕ) := Fin r → Fin c → Triple
abbrev CodeTable (d : ℕ) := Fin 6 → CodeMat d d

def unpack {r c : ℕ} (M : CodeMat r c) : Matrix (Fin r) (Fin c) ℚ :=
  Matrix.of fun i j => value (M i j)

def readCode {d : ℕ} (C : CodeTable d) : Table 6 d :=
  fun i => unpack (C i)

end QuantumSynergy
