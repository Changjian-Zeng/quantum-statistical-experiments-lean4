import QuantumCommon.PairBorn

noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped ComplexOrder MatrixOrder Kronecker
variable {k d a r : ℕ} {c : ℂ}

variable {F : Type} {δ : ℝ}

variable [Fintype F] [DecidableEq F]

/-- One instrument, followed by a choice based only on the requested measurement. -/
def uniformReadout (P Q : Matrix F F ℂ) (K : Fin d → Fin d → Matrix (Fin 2) F ℂ)
    (w : Fin d → F → ℂ) : Prop :=
  instrumentComplete K w ∧
  ∀ (I : Type) [Fintype I] (M : I → Matrix F F ℂ), (∀ i, (M i).PosSemidef) → ∑ i, M i = 1 →
    ∃ V : Fin d → Fin d → Matrix (I ⊕ Fin 2) (Fin 2) ℂ, (∀ i j, (V i j)ᴴ * V i j = 1) ∧
    ∀ u, 0 ≤ u → readoutRisk (bornLaw P K w V) (bornLaw Q K w V) u ≤
      (2:ℝ)^14 * (d:ℝ)^2 * readoutRisk (testRow M P) (testRow M Q) u

theorem pair_fixed {x y a b v z : Fin d → F → ℂ} {p q : Fin d → ℝ}
    {τ : ℝ} {s : Fin d → Fin d → ℝ} {D : Matrix (Fin d) (Fin d) ℂ}
    [DecidableRel (weakPrefix x y τ)] (g : PairData x y a b v z p q τ s D) :
    ∃ K : Fin d → Fin d → Matrix (Fin 2) F ℂ, ∃ w, uniformReadout
      (spectralState x p) (spectralState y q) K w := by
  have hpos (i j : Fin d) (h : weakPrefix x y τ i j) : 0 < s i j := by
    have hd : 0 < d := Nat.zero_lt_of_lt i.isLt
    exact lt_of_lt_of_le (by positivity) (g.hs i j h)
  obtain ⟨w,hw,hw',hk⟩ := pair_instrument x y a b (weakPrefix x y τ) s D
    (prefix_down x y τ) g.ax g.by' g.ay g.bx g.dual g.hx g.fa g.fb
    (fun i => (g.hr i).trans (by norm_num)) (fun j => (g.hc j).trans (by norm_num))
    g.hn hpos
  refine ⟨_, w, hk, ?_⟩
  intro I inst M hm hs
  obtain ⟨V,hV,h⟩ := pair_joint g M hm hs w hw hw' hk
  exact ⟨V,hV,by rw [born_resolve,born_resolve]; exact h⟩

end QuantumCommon
