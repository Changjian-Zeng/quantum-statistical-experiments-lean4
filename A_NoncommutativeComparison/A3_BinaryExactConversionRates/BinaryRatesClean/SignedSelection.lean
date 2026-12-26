import SignedBranch
import NormalizedGap

noncomputable section
namespace RayForms
open Matrix QCert Real
open scoped MatrixOrder ComplexOrder

variable {J E F : Type} [Fintype J] [Fintype E] [Fintype F] [DecidableEq F]

theorem signed_selection (U : J → Matrix E F ℂ) {a b σ : J → ℝ} {C N L θ K : ℝ}
    (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i)
    (le : ∀ i, (U i)ᴴ * U i ≤ b i • (1 : Sq F))
    (hs : ∀ i, σ i ≤ 1) (sum : (∑ i, σ i • ((U i)ᴴ * U i)) = 1)
    (ht : 0 < θ) (hn : 0 ≤ N) (hk : C + L ≤ K) (lo : ∀ i, exp (-C * N) * b i ≤ a i)
    (gap : (∑ i, b i ^ (1-θ) * a i ^ θ) < exp (N*L) ^ θ)
    {v : F → ℂ} (hv : (∑ k, ‖v k‖^2) = 1) :
    ∃ i, a i / b i < exp (N*L) ∧ exp (-K * θ * N) < (∑ k, ‖(U i *ᵥ v) k‖^2) / b i := by
  obtain ⟨i,lt⟩ := signed_branch U hs sum hv (rpow_pos_of_pos (exp_pos _) _) gap
  exact ⟨i,normalized_exp (ha i) (hb i) (branch_norm (U i) (le i) hv) ht (lo i) lt hk hn⟩

end RayForms
#print axioms RayForms.signed_selection