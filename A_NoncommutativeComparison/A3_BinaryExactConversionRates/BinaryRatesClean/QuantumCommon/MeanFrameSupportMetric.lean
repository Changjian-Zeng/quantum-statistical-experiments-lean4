import QuantumCommon.MeanTotal
import QuantumCommon.MeanFrameSupport

/-! Rectangular intertwining of real powers and exact invariance of
the quadratic statistic under simultaneous support compression. This does
not invert a singular matrix or change the scalar convention at zero. -/
namespace QuantumCommon
open Matrix QCert BlockDiagMemory
open scoped ComplexOrder
set_option maxHeartbeats 1700000
variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    {R X : Sq I} {S : Sq J} {V : Matrix I J ℂ}

theorem frame_diag_map (P : Matrix I J ℂ) (d : I → ℝ) (e : J → ℝ) (f : ℝ → ℝ)
    (h : realDiag d * P = P * realDiag e) :
    realDiag (fun i => f (d i)) * P = P * realDiag (fun j => f (e j)) := by
  ext i j
  have he := congrArg (fun Q : Matrix I J ℂ => Q i j) h
  simp only [realDiag,diagonal_mul,mul_diagonal] at he ⊢
  by_cases hp : P i j = 0
  · rw [hp,mul_zero,zero_mul]
  · rw [mul_comm (P i j)] at he
    have hd := Complex.ofReal_injective (mul_right_cancel₀ hp he)
    rw [hd,mul_comm]

theorem frame_intertwine_mpow (hr : R.IsHermitian) (hs : S.IsHermitian)
    (h : R * V = V * S) (p : ℝ) : mpow R p * V = V * mpow S p := by
  let U : Sq I := hr.eigenvectorUnitary
  let W : Sq J := hs.eigenvectorUnitary
  let d := hr.eigenvalues
  let e := hs.eigenvalues
  have u₁ : Uᴴ * U = 1 := Unitary.coe_star_mul_self hr.eigenvectorUnitary
  have u₂ : U * Uᴴ = 1 := Unitary.coe_mul_star_self hr.eigenvectorUnitary
  have w₁ : Wᴴ * W = 1 := Unitary.coe_star_mul_self hs.eigenvectorUnitary
  have w₂ : W * Wᴴ = 1 := Unitary.coe_mul_star_self hs.eigenvectorUnitary
  have h₁ : realDiag d * (Uᴴ * (V * W)) = Uᴴ * (V * W) * realDiag e := by
    have hh := congrArg (fun X : Matrix I J ℂ => Uᴴ * X * W) h
    rw [spec_eq hr,spec_eq hs] at hh
    change Uᴴ * (U * realDiag d * Uᴴ * V) * W =
      Uᴴ * (V * (W * realDiag e * Wᴴ)) * W at hh
    simp only [Matrix.mul_assoc,w₁,Matrix.mul_one] at hh ⊢
    rw [← Matrix.mul_assoc Uᴴ U,u₁,Matrix.one_mul] at hh
    exact hh
  have h₂ := frame_diag_map _ _ _ (fun x => x^p) h₁
  have hh := congrArg (fun X : Matrix I J ℂ => U * X * Wᴴ) h₂
  rw [mpow_eq hr,mpow_eq hs]
  change U * realDiag (fun i => d i ^ p) * Uᴴ * V =
    V * (W * realDiag (fun j => e j ^ p) * Wᴴ)
  simp only [Matrix.mul_assoc,w₂,Matrix.mul_one] at hh ⊢
  rw [← Matrix.mul_assoc U Uᴴ,u₂,Matrix.one_mul] at hh
  exact hh

theorem frame_support_pair (hr : R.PosSemidef) (hx : X.IsHermitian) (hv : Vᴴ * V = 1)
    (hf : V * Vᴴ * R = R) (hX : V * Vᴴ * X = X) :
    meanPair (Vᴴ * R * V) (Vᴴ * X * V) (Vᴴ * X * V) = meanPair R X X := by
  let M := mpow R (-1/2)
  let m := mpow (Vᴴ * R * V) (-1/2)
  let Y := Vᴴ * X * V
  have hM : M * V = V * m := by
    apply frame_intertwine_mpow hr.1 (hr.conjTranspose_mul_mul_same V).1
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc,hf]
  have hY : X * V = V * Y := by
    unfold Y
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc,hX]
  have hX' : X * (V * Vᴴ) = X := by
    have h := congrArg Matrix.conjTranspose hX
    rwa [conjTranspose_mul,conjTranspose_mul,conjTranspose_conjTranspose,hx.eq] at h
  have he : M * X * M * X * V = V * (m * Y * m * Y) := by
    simp only [Matrix.mul_assoc]
    rw [hY,← Matrix.mul_assoc M V,hM,Matrix.mul_assoc V,← Matrix.mul_assoc X V,hY,
      Matrix.mul_assoc V,← Matrix.mul_assoc M V,hM,Matrix.mul_assoc]
  change (m * Y * m * Y).trace.re = (M * X * M * X).trace.re
  rw [← Matrix.one_mul (m * Y * m * Y),← hv,Matrix.mul_assoc,← he,trace_mul_comm]
  simp only [Matrix.mul_assoc,hX']

theorem frame_support_moment {τ : Type} [Fintype τ] {A : τ → Sq I}
    (ha : ∀ i, (A i).PosSemidef) (hv : Vᴴ * V = 1) (hf : ∀ i, V * Vᴴ * A i = A i) :
    meanMoment (fun i => Vᴴ * A i * V) = meanMoment A := by
  have hr : (∑ i, A i).PosSemidef := posSemidef_sum _ fun i _ => ha i
  have hR : V * Vᴴ * (∑ i, A i) = ∑ i, A i := by
    rw [Matrix.mul_sum]
    exact Finset.sum_congr rfl (fun i _ => hf i)
  unfold meanMoment
  apply Finset.sum_congr rfl
  intro i _
  simpa only [Matrix.mul_sum,Matrix.sum_mul] using
    frame_support_pair hr (ha i).1 hv hR (hf i)

end QuantumCommon
