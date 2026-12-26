import QuantumCommon.Core

/-! Two adjacent columns of the spin coupling decomposition. -/
noncomputable section
namespace QuantumCommon
open Matrix

def spinCGJ (n : ℕ) : Matrix (Fin 2 × Fin (n+2)) (Fin (n+3)) ℂ :=
  Matrix.of fun r j =>
    if j.val = r.2.val + r.1.val then
      if r.1 = 0 then (Real.sqrt (((n+2-r.2.val : ℕ) : ℝ)/(n+2 : ℕ)) : ℂ)
      else (Real.sqrt (((r.2.val+1 : ℕ) : ℝ)/(n+2 : ℕ)) : ℂ)
    else 0

def spinCGK (n : ℕ) : Matrix (Fin 2 × Fin (n+2)) (Fin (n+1)) ℂ :=
  Matrix.of fun r j =>
    if j.val+1 = r.2.val + r.1.val then
      if r.1 = 0 then (Real.sqrt ((r.2.val : ℝ)/(n+2 : ℕ)) : ℂ)
      else -(Real.sqrt (((n+1-r.2.val : ℕ) : ℝ)/(n+2 : ℕ)) : ℂ)
    else 0

theorem spin_cg_j_zero (n : ℕ) (m : Fin (n+2)) (j : Fin (n+3)) :
    spinCGJ n (0,m) j =
      if j.val = m.val then (Real.sqrt (((n+2-m.val : ℕ) : ℝ)/(n+2 : ℕ)) : ℂ)
      else 0 := by simp [spinCGJ]

theorem spin_cg_j_one (n : ℕ) (m : Fin (n+2)) (j : Fin (n+3)) :
    spinCGJ n (1,m) j =
      if j.val = m.val+1 then (Real.sqrt (((m.val+1 : ℕ) : ℝ)/(n+2 : ℕ)) : ℂ)
      else 0 := by simp [spinCGJ]

theorem spin_cg_k_zero (n : ℕ) (m : Fin (n+2)) (j : Fin (n+1)) :
    spinCGK n (0,m) j =
      if j.val+1 = m.val then (Real.sqrt ((m.val : ℝ)/(n+2 : ℕ)) : ℂ)
      else 0 := by simp [spinCGK]

theorem spin_cg_k_one (n : ℕ) (m : Fin (n+2)) (j : Fin (n+1)) :
    spinCGK n (1,m) j =
      if j.val = m.val then -(Real.sqrt (((n+1-m.val : ℕ) : ℝ)/(n+2 : ℕ)) : ℂ)
      else 0 := by simp [spinCGK]

end QuantumCommon
