import QuantumCommon.PairEnergy
import QuantumCommon.RiskMeasured

noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped ComplexOrder MatrixOrder Kronecker
variable {k d a r : ℕ} {c : ℂ}

variable {F : Type} {δ : ℝ}

variable [Fintype F] [DecidableEq F] {I : Type} [Fintype I]

theorem pair_read (x y : Fin d → F → ℂ) (p q : Fin d → ℝ)
    (a b v w : F → ℂ) {P Q : I → ℝ} (i j i' j' : Fin d)
    (hv : ∑ t, ‖v t‖^2 = 1) (hw : ∑ t, ‖w t‖^2 = 1)
    (hc : 2 * ‖c‖ ≤ δ) (h : ‖c‖ ≤ 2 * ‖star v ⬝ᵥ w‖)
    (hδ : 1 / (32 * (d : ℝ)) ≤ δ) (hδ' : δ ≤ 3/32)
    (hp : ∀ l, 0 ≤ p l) (hq : ∀ l, 0 ≤ q l)
    (h₁ : prefixEnergy x p a ≤ p i) (h₂ : prefixEnergy x p b ≤ p i')
    (h₃ : prefixEnergy y q a ≤ q j') (h₄ : prefixEnergy y q b ≤ q j)
    (M : I → Matrix F F ℂ) (hm : ∀ i, (M i).PosSemidef) (hs : ∑ i, M i = 1)
    (ha : ∀ u, 0 ≤ u → min (p i) (u*q j') ≤ 8192*d*readoutRisk P Q u)
    (hb : ∀ u, 0 ≤ u → min (p i') (u*q j) ≤ 8192*d*readoutRisk P Q u)
    (he : ∀ u, 0 ≤ u → min (p i') (u*q j') ≤ 8192*d*readoutRisk P Q u) :
    ∃ V : Matrix (I ⊕ Fin 2) (Fin 2) ℂ, Vᴴ * V = 1 ∧
      ∀ u, 0 ≤ u → readoutRisk (branchLaw x p (V * pairBranch a b δ c))
        (branchLaw y q (V * pairBranch a b δ c)) u ≤
      512*d * readoutRisk (fun l => p i * readoutLaw M v l)
        (fun l => q j * readoutLaw M w l) u + (49152*d*readoutRisk P Q u)*δ := by
  have hd : 0 < d := Nat.zero_lt_of_lt i.isLt
  have ht : 0 < δ := lt_of_lt_of_le (by positivity) hδ
  obtain ⟨hn,hc',hg⟩ := pair_column ht hc
  have hu : ‖c/(δ:ℂ)‖ ≤ (2/δ)*‖star v ⬝ᵥ w‖ := by
    rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ht,div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right h ht.le
  obtain ⟨V,hV,hout⟩ := risk_measured (pairColumn δ c) hn hv hw
    (by rw [hc']; exact hg)
    (by rw [hc']; exact hu) hd hδ hδ' (hp i) (hq j) (hp i') (hq j') M hm hs ha hb he
  exact ⟨V,hV,hout _ _ (pair_energy a b x p V ht.le hp h₁ h₂)
    (pair_energy a b y q V ht.le hq h₃ h₄)⟩

end QuantumCommon
