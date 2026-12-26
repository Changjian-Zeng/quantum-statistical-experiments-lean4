import QuantumCommon.RiskCell
import QuantumCommon.ReadoutMeasured

/-! A single isometry for a pair, valid for every nonnegative prior. -/
noncomputable section
namespace QuantumCommon
open Matrix
open scoped ComplexOrder MatrixOrder

theorem risk_norm {O : Type} [Fintype O] {V : Matrix O (Fin 2) ℂ}
    {X : Matrix (Fin 2) (Fin 2) ℂ} (hV : Vᴴ * V = 1)
    (hX : ∀ j, ∑ t, ‖X t j‖^2 = 1) (j : Fin 2) : ∑ t, ‖(V * X) t j‖^2 = 1 := by
  have h : (V * X)ᴴ * (V * X) = Xᴴ * X := by
    rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Vᴴ, hV, Matrix.one_mul]
  have he : ((V * X)ᴴ * (V * X)) j j = (Xᴴ * X) j j := by rw [h]
  rw [Matrix.mul_apply, Matrix.mul_apply (M := Xᴴ)] at he
  simp only [Matrix.conjTranspose_apply, mul_comm, Complex.star_def,
    Complex.mul_conj, Complex.normSq_eq_norm_sq, ← Complex.ofReal_sum, hX] at he
  exact Complex.ofReal_injective he

theorem risk_measured {F I : Type} [Fintype F] [DecidableEq F] [Fintype I]
    {d : ℕ} {v w : F → ℂ} {P Q : I → ℝ} {p q p' q' δ : ℝ}
    (X : Matrix (Fin 2) (Fin 2) ℂ) (hnX : ∀ j, ∑ t, ‖X t j‖^2 = 1)
    (hv : ∑ t, ‖v t‖^2 = 1) (hw : ∑ t, ‖w t‖^2 = 1)
    (hc : ‖∑ t, star (X t 0) * X t 1‖ ≤ 1/2)
    (h : ‖∑ t, star (X t 0) * X t 1‖ ≤ (2 / δ) * ‖star v ⬝ᵥ w‖)
    (hd : 0 < d) (hδ : 1 / (32 * (d : ℝ)) ≤ δ) (hδ' : δ ≤ 3/32)
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hp' : 0 ≤ p') (hq' : 0 ≤ q')
    (M : I → Matrix F F ℂ) (hm : ∀ i, (M i).PosSemidef) (hs : ∑ i, M i = 1)
    (h₀ : ∀ u, 0 ≤ u → min p (u * q') ≤ 8192 * (d : ℝ) * readoutRisk P Q u)
    (h₁ : ∀ u, 0 ≤ u → min p' (u * q) ≤ 8192 * (d : ℝ) * readoutRisk P Q u)
    (h₂ : ∀ u, 0 ≤ u → min p' (u * q') ≤ 8192 * (d : ℝ) * readoutRisk P Q u) :
    ∃ V : Matrix (I ⊕ Fin 2) (Fin 2) ℂ, Vᴴ * V = 1 ∧ ∀ A B : I ⊕ Fin 2 → ℝ,
      (∀ t, A t ≤ 2 * δ * (p * ‖(V * X) t 0‖^2 + p' * ‖(V * X) t 1‖^2)) →
      (∀ t, B t ≤ 2 * δ * (q' * ‖(V * X) t 0‖^2 + q * ‖(V * X) t 1‖^2)) →
      ∀ u, 0 ≤ u → readoutRisk A B u ≤ 512 * (d : ℝ) *
        readoutRisk (fun l => p * readoutLaw M v l) (fun l => q * readoutLaw M w l) u +
        (49152 * (d : ℝ) * readoutRisk P Q u) * δ := by
  have ht : 0 < δ := lt_of_lt_of_le (by positivity) hδ
  have hk : 1/2 ≤ 2 / δ := (le_div_iff₀ ht).mpr (by linarith)
  obtain ⟨V, hV, hT⟩ := readout_measured X hnX hv hw hc hk h M hm hs
  refine ⟨V, hV, ?_⟩
  intro A B ha hb u hu
  refine risk_cell (v := fun t => ‖(V * X) t 0‖^2) (w := fun t => ‖(V * X) t 1‖^2)
    hd hδ hp hq hp' hq' hu (fun _ => sq_nonneg _) (fun _ => sq_nonneg _)
    (risk_norm hV hnX 0) (risk_norm hV hnX 1) ha hb ?_ (h₀ u hu) (h₁ u hu) (h₂ u hu)
  simpa only [readoutRisk, mul_assoc] using hT p (u * q) hp (mul_nonneg hu hq)

end QuantumCommon


