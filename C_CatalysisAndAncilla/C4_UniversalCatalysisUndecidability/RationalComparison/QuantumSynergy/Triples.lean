import Mathlib.Computability.Partrec
import Mathlib.Analysis.SpecialFunctions.Log.Basic

namespace QuantumSynergy

abbrev Triple := ℕ × ℕ × ℕ
def value (a : Triple) : ℚ := ((a.1 : ℚ) - a.2.1) / (a.2.2 + 1)

def tplus (a b : Triple) : Triple :=
  (a.1*(b.2.2+1) + b.1*(a.2.2+1),a.2.1*(b.2.2+1)+b.2.1*(a.2.2+1),
    a.2.2*b.2.2+a.2.2+b.2.2)

def ttimes (a b : Triple) : Triple :=
  (a.1*b.1 + a.2.1*b.2.1,a.1*b.2.1+a.2.1*b.1,a.2.2*b.2.2+a.2.2+b.2.2)

def teq (a b : Triple) : Bool :=
  decide (a.1*(b.2.2+1)+b.2.1*(a.2.2+1) = b.1*(a.2.2+1)+a.2.1*(b.2.2+1))

end QuantumSynergy
