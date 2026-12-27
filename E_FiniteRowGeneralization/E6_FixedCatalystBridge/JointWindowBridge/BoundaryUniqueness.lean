import CompleteReturn
import FourierConstant
import CircleConvolution

namespace LieMemory
open Matrix MeasureTheory AddCircle
open scoped ComplexConjugate

local notation "𝕋" => AddCircle (1 : ℝ)
local notation "μ" => (@haarAddCircle 1 inferInstance)

variable {d : ℕ}

def BoundaryRegular (F : 𝕋 → Space d) : Prop :=
  ∀ i j, Integrable (fun t => F t i j) μ ∧
    (∃ b : ℝ, ∀ᵐ t ∂μ, ‖F t i j‖ ≤ b) ∧
    ∀ n : ℤ, 0 < n → (∫ t, fourier n t * F t i j ∂μ) = 0

theorem boundary_product_tests {A B : 𝕋 → Space d}
    (ha : BoundaryRegular A) (hb : BoundaryRegular B) (i j : Fin d) :
    Integrable (fun t => (A t * B t) i j) μ ∧
      ∀ n : ℤ, 0 < n → (∫ t, fourier n t * (A t * B t) i j ∂μ) = 0 := by
  let f (k : Fin d) (t : 𝕋) := A t i k * B t k j
  have h (k : Fin d) : Integrable (f k) μ ∧
      ∀ n : ℤ, 0 < n → (∫ t, fourier n t * f k t ∂μ) = 0 := by
    obtain ⟨hA, ⟨_, bA⟩, nA⟩ := ha i k
    obtain ⟨hB, ⟨_, bB⟩, nB⟩ := hb k j
    have H := conv_product hA hB bA bB nA nB
    exact ⟨H.1, H.2.2.1⟩
  have H := fourier_weighted_sum (fun _ => (1 : ℂ)) f
    (fun k => (h k).1) (fun k => (h k).2)
  simpa only [Matrix.mul_apply, f, one_mul] using H

theorem boundary_product_adjoint {G H J K : Space d}
    (hgram : Gᴴ * G = Jᴴ * J) (hgh : G * H = 1) (hjk : J * K = 1) :
    (J * H)ᴴ = G * K := by
  calc
    (J * H)ᴴ = Hᴴ * (Jᴴ * (J * K)) := by rw [hjk, Matrix.mul_one, conjTranspose_mul]
    _ = (G * H)ᴴ * (G * K) := by
      rw [← Matrix.mul_assoc Jᴴ J K, ← hgram, conjTranspose_mul]
      simp only [Matrix.mul_assoc]
    _ = G * K := by rw [hgh, conjTranspose_one, Matrix.one_mul]

theorem boundary_product_unitary {G H J K : Space d}
    (hgram : Gᴴ * G = Jᴴ * J) (hgh : G * H = 1 ∧ H * G = 1)
    (hjk : J * K = 1 ∧ K * J = 1) : J * H ∈ unitaryGroup (Fin d) ℂ := by
  change (J * H)ᴴ * (J * H) = 1 ∧ J * H * (J * H)ᴴ = 1
  rw [boundary_product_adjoint hgram hgh.1 hjk.1]
  constructor
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc K J H, hjk.2, Matrix.one_mul, hgh.1]
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc H G K, hgh.2, Matrix.one_mul, hjk.1]

theorem boundary_uniqueness {G H J K : 𝕋 → Space d}
    (g : BoundaryRegular G) (h : BoundaryRegular H)
    (j : BoundaryRegular J) (k : BoundaryRegular K)
    (hgram : ∀ᵐ t ∂μ, (G t)ᴴ * G t = (J t)ᴴ * J t)
    (hgh : ∀ᵐ t ∂μ, G t * H t = 1 ∧ H t * G t = 1)
    (hjk : ∀ᵐ t ∂μ, J t * K t = 1 ∧ K t * J t = 1) :
    ∃ U : Space d, U ∈ unitaryGroup (Fin d) ℂ ∧ ∀ᵐ t ∂μ, J t = U * G t := by
  let U : Space d := Matrix.of fun a b => ∫ t, (J t * H t) a b ∂μ
  have eq : ∀ᵐ t ∂μ, J t * H t = U := by
    have e : ∀ᵐ t ∂μ, ∀ a b, (J t * H t) a b = U a b := by
      refine ae_all_iff.mpr fun a => ae_all_iff.mpr fun b => ?_
      have hp := boundary_product_tests j h a b
      have hq := boundary_product_tests g k b a
      apply fourier_cross_constant (g := fun t => (G t * K t) b a) hp.1 _ hp.2 hq.2
      filter_upwards [hgram, hgh, hjk] with t e₀ e₁ e₂
      rw [← boundary_product_adjoint e₀ e₁.1 e₂.1, conjTranspose_apply]
      exact starRingEnd_self_apply _
    filter_upwards [e] with t ht
    exact Matrix.ext ht
  have hu : ∀ᵐ t ∂μ, U ∈ unitaryGroup (Fin d) ℂ ∧ J t = U * G t := by
    filter_upwards [hgram, hgh, hjk, eq] with t e₀ e₁ e₂ et
    rw [← et]
    refine ⟨boundary_product_unitary e₀ e₁ e₂, ?_⟩
    rw [Matrix.mul_assoc, e₁.2, Matrix.mul_one]
  obtain ⟨_, hU, _⟩ := hu.exists
  exact ⟨U, hU, hu.mono fun _ ht => ht.2⟩

end LieMemory
