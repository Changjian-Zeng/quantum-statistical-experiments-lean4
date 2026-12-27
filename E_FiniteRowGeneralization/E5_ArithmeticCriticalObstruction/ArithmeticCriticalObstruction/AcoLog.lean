import AcoModel

namespace ArithmeticCriticalObstruction
open Matrix Finset QuantumCommon BlockDiagMemory QCert
open scoped MatrixOrder ComplexOrder Kronecker

variable {u v : ℝ}

theorem log_level (hu : 0 < u) (hv : 0 < v) (h : 1 < u) (i : Site) :
    Real.log (level u v i) = Real.log (gain u v) - Real.log u *
      (pos (Real.log v / Real.log u) i.1 + (if i.2 then Real.log 5 / Real.log u else 0)) := by
  have a : Real.log u ≠ 0 := (Real.log_pos h).ne'
  rw [level, Real.log_mul (gain_pos hu hv).ne' (raw_pos hu hv i).ne']
  rcases i with ⟨⟨b,c⟩,d⟩
  cases b <;> cases c <;> cases d <;>
    simp [pos,raw,horiz,height,one_div,Real.log_mul,hu.ne',hv.ne'] <;>
    field_simp <;> ring_nf

end ArithmeticCriticalObstruction

