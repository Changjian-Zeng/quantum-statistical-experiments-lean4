import QuantumCommon.PeakPair
import QuantumCommon.ArcCut

noncomputable section
namespace QuantumCommon

open Matrix CatalystCenterPetz
open scoped Kronecker ComplexOrder MatrixOrder

variable {d a r : ℕ} {E P : Matrix (Fin d) (Fin d) ℂ} {Q : Matrix (Fin a) (Fin a) ℂ}
  {L : Fin r → Matrix (Fin d × Fin a) (Fin d × Fin a) ℂ}

/-- Minimality concerns only the first rank. The same pair of compressed
words supplies one new admissible pair for every branch simultaneously. -/
theorem peak_gram [NeZero d] [NeZero a] {A : Matrix (Fin d) (Fin d) ℂ}
    {B : Matrix (Fin a) (Fin a) ℂ} (hp : arcAdmissible L E P Q)
    (hm : ∀ P' Q', arcAdmissible L E P' Q' → P.rank ≤ P'.rank)
    (hl : ∀ j, (L j).IsHermitian)
    (hc : ∀ j, L j * (A ⊗ₖ B) = (A ⊗ₖ B) * L j)
    (ha : P * A * P ≠ 0) (hb : Q * B * Q ≠ 0) :
    ∃ c : ℂ, (P * A * P)ᴴ * (P * A * P) = c • P := by
  obtain ⟨hP, _, hep, _, _, hL⟩ := hp
  let U := P * A * P
  let V := Q * B * Q
  have hj (j) : L j * ((Uᴴ * U) ⊗ₖ (Vᴴ * V)) = ((Uᴴ * U) ⊗ₖ (Vᴴ * V)) * L j := by
    have hw : L j * (U ⊗ₖ V) = (U ⊗ₖ V) * L j := by
      unfold U V
      rw [mul_kronecker_mul, mul_kronecker_mul]
      exact Commute.mul_right (Commute.mul_right (hL j) (hc j)) (hL j)
    have hw' : L j * (U ⊗ₖ V)ᴴ = (U ⊗ₖ V)ᴴ * L j := by
      simpa only [conjTranspose_mul, (hl j).eq] using congrArg Matrix.conjTranspose hw.symm
    rw [mul_kronecker_mul, ← conjTranspose_kronecker]
    exact Commute.mul_right hw' hw
  obtain ⟨P', Q', hp', hn', hq', hnq', hcomm, hs⟩ :=
    peak_pair (posSemidef_conjTranspose_mul_self U) (mt conjTranspose_mul_self_eq_zero.mp ha)
      (posSemidef_conjTranspose_mul_self V) (mt conjTranspose_mul_self_eq_zero.mp hb)
  have hfix : U * P = U := by unfold U; rw [Matrix.mul_assoc, hP.2]
  have hfix' : P * Uᴴ = Uᴴ := by
    simpa only [conjTranspose_mul, hP.1.eq] using congrArg Matrix.conjTranspose hfix
  obtain ⟨hpp, hle, heq⟩ := hs P hP (by rw [← Matrix.mul_assoc, hfix'])
  have he' : E * P' = P' := by
    calc
      _ = E * (P * P') := by rw [hpp]
      _ = P' := by rw [← Matrix.mul_assoc, hep, hpp]
  exact heq (le_antisymm hle
    (hm P' Q' ⟨hp', hn', he', hq', hnq', fun j => hcomm (L j) (hj j)⟩))

end QuantumCommon
