import QuantumCommon.JdGramAngle
import QuantumCommon.JdGramBlock

noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped ComplexOrder MatrixOrder
set_option maxHeartbeats 1400000

open QCert

def jdGramRays (t : ℝ) : Fin 2 → Fin 2 → ℂ :=
  ![![1, 0], ![(t : ℂ), (Real.sqrt (1-t^2) : ℂ)]]

theorem jdGram_overlap {t : ℝ} (ht : 0 ≤ t) (hu : t ≤ 1) (i j : Fin 2) :
    star (jdGramRays t i) ⬝ᵥ jdGramRays t j = ((if i = j then 1 else t : ℝ) : ℂ) := by
  have he : ((Real.sqrt (1-t^2) : ℂ))^2 = 1-(t : ℂ)^2 := by
    exact_mod_cast Real.sq_sqrt (show 0 ≤ 1-t^2 by nlinarith)
  fin_cases i <;> fin_cases j <;> simp [jdGramRays, dotProduct, Fin.sum_univ_two]
  linear_combination he

variable {δ : Fin 2 → Type}

theorem jdGram_match {F : Type} [Fintype F] {z : Fin 2 → F → ℂ} {t : ℝ}
    (hz : ∀ i j, star (z i) ⬝ᵥ z j = ((if i = j then 1 else t : ℝ) : ℂ))
    (ht : 0 < t) (G : Sq (Σ i, δ i)) (x y : Σ i, δ i) :
    (star (z x.1) ⬝ᵥ z y.1) * jdGramScaled t G x y = G x y := by
  rw [hz]
  by_cases e : x.1 = y.1
  · simp [jdGramScaled, e]
  · simp [jdGramScaled, e, ht.ne']

variable [∀ i, Fintype (δ i)]

/-- The two-row quadratic bounds on the residual supply a single completion
on the original coordinates, including any common null directions. -/
theorem jdGram_pair_input {I O E F : Type}
    [Fintype I] [Fintype O] [Fintype E] [Fintype F]
    {Z : Fin 2 → Sq I} {S : Fin 2 → Sq O} {z : Fin 2 → F → ℂ}
    (A : Matrix I (Σ i, δ i) ℂ) (X : (i : Fin 2) → Sq (δ i))
    (L : E → Matrix O (Σ i, δ i) ℂ) (G : Sq (Σ i, δ i))
    (hX : ∀ i, (X i).PosSemidef)
    (ha : ∀ i, columns A i * X i * (columns A i)ᴴ = Z i)
    (hs : ∀ i, (∑ e, columns (L e) i * X i * (columns (L e) i)ᴴ) = S i)
    (hg : G = Aᴴ * A - ∑ e, (L e)ᴴ * L e)
    {ρ ξ : ℝ} (hρ : 0 ≤ ρ) (hξ : ξ ^ 2 ≤ (1-ρ) / (3+ρ))
    (u : (i : Fin 2) → (δ i → ℂ) → ℝ)
    (hd : ∀ i x, (1-ξ^2)*(u i x)^2 ≤ (star x ⬝ᵥ (jdGramPart G i i *ᵥ x)).re)
    (hc : ∀ x y, ‖star x ⬝ᵥ (jdGramPart G 0 1 *ᵥ y)‖ ≤ (ρ+ξ^2)*u 0 x*u 1 y)
    (hz : ∀ i j, star (z i) ⬝ᵥ z j = ((if i = j then 1 else (1+ρ)/2 : ℝ) : ℂ)) :
    JdGramInput Z S z := by
  have hh : G.IsHermitian := by
    rw [hg]
    exact (posSemidef_conjTranspose_mul_self A).isHermitian.sub
      (posSemidef_sum _ (fun e _ => posSemidef_conjTranspose_mul_self (L e))).isHermitian
  refine ⟨δ, inferInstance, E, inferInstance, A, X, L, jdGramScaled ((1+ρ)/2) G, hX, ha, hs,
    jdGram_angle hh hρ hξ u hd hc, fun x y => ?_⟩
  rw [← hg]
  exact jdGram_match hz (by linarith) G x y

end QuantumCommon
