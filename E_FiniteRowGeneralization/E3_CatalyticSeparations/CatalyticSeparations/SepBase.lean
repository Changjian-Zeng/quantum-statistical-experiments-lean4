import QuantumCommon.Operational
import QuantumCommon.Core
import QuantumCommon.MeanTrace
namespace CatSep
open QuantumCommon QCert BlockDiagMemory Matrix
open scoped MatrixOrder ComplexOrder Kronecker

def t (k : ℕ) : ℝ := ↑(1 / (8 * (k : ℚ)^2) : ℚ)
def w (k : ℕ) : ℝ := 1 - (1 - t k)^k
def center : Sq (Fin 2) := !![1, 0; 0, 0]
def side (s : Bool) : Sq (Fin 2) :=
  if s then !![((1/2:ℚ):ℂ), -(((1/2:ℚ):ℂ)); -(((1/2:ℚ):ℂ)), ((1/2:ℚ):ℂ)] else !![((1/2:ℚ):ℂ), ((1/2:ℚ):ℂ); ((1/2:ℚ):ℂ), ((1/2:ℚ):ℂ)]
def mix (s : Bool) (u : ℝ) : Sq (Fin 2) := ((↑(1-u):ℂ)) • center + (u:ℂ) • side s
def src (k : ℕ) : Fin 3 → Sq (Fin 3) :=
  ![diagonal ![((1/2:ℚ):ℂ), ((1/2:ℚ):ℂ), 0], diagonal ![1-(w k : ℂ), 0, (w k : ℂ)],
    diagonal ![0, 1-2*(w k : ℂ), 2*(w k : ℂ)]]
def dst (k : ℕ) (b : Bool) : Fin 3 → Sq (Fin 2) :=
  ![center, mix false (t k), mix b (2 * t k)]

theorem t_eq (k : ℕ) : t k = 1 / (8 * (k : ℝ)^2) := by
  norm_num [t]

theorem mix_eq (s : Bool) (u : ℝ) : mix s u = (1-u) • center + u • side s := by
  simp only [mix, Complex.coe_smul]

end CatSep
