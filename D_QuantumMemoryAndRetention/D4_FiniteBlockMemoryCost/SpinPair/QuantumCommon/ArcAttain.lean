import QuantumCommon.ArcMatrixIdentity

noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped ComplexOrder MatrixOrder

open Real

variable {U V W X Y : Matrix (Fin 2) (Fin 2) ℂ}
variable {p q c s u v ℓ a b r z i j : ℝ}


theorem arc_real_field (p z i : ℝ) : arcField p z (i : ℂ) = arcEnergy p z i := by
  simp [arcField, arcEnergy, Complex.normSq_apply, sq]

theorem arc_attain (hW : Wᴴ * W = 1)
    (hp : 0 < p) (hp' : p < 1/2) (hq : 0 < q) (hq' : q < 1/2)
    (hc : c^2+s^2=1) (h : arcTie p q c s u v ℓ a b r) :
    IsQuantumState (arcRotate W v u r) ∧
    arcRelative (arcRotate W v u r) (W * spinDiag p 1 * Wᴴ) = bandLevel p q s a b r ℓ ∧
    arcRelative (arcRotate W v u r) (arcRotate W c s q) = bandLevel p q s a b r ℓ := by
  obtain ⟨h₁,h₂,_⟩ := arc_level hp hp' hq hq' h
  obtain ⟨_,_,_,hv,_,_,_,_,hr,hr',_⟩ := h
  have hu := arc_unit_pair hW (spin_bits_unit (show v^2+u^2=1 by linarith))
  have h₃ : Wᴴ*(W*spinBits v u) = spinBits v u := by
    rw [← Matrix.mul_assoc,hW,Matrix.one_mul]
  have h₄ : spinBits v u 0 0 = v := by simp [spinBits,spinBit]
  have h₅ : spinBits v u 1 0 = u := by simp [spinBits,spinBit]
  refine ⟨arc_diag_state hr.le hr'.le hu,?_,?_⟩
  · rw [arcRotate,arc_relative_formula hW hu hr.le hr'.le hp hp',h₃,h₅,arc_real_field]
    exact h₁
  · change arcRelative (_ * spinDiag r 1 * _) (arcRotate W c s q) = _
    rw [arc_rotated hW hu hc hr.le hr'.le hq hq',h₃,h₄,h₅,
      ← Complex.ofReal_mul,← Complex.ofReal_mul,← Complex.ofReal_sub,arc_real_field]
    exact h₂

end QuantumCommon
