import QuantumCommon.AdaptiveReduction
import QuantumCommon.PairBorn

noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped ComplexOrder MatrixOrder Kronecker
variable {k d a r : ℕ} {c : ℂ}

variable {F : Type} {δ : ℝ}

/-- The source fixes the instrument before the weights, test, or isometries are chosen. -/
theorem adaptive_source (x y : Fin d → Fin d → ℂ)
    (hx : ∑ i, vecProj (x i) = 1) (hy : ∑ i, vecProj (y i) = 1)
    (nx : ∀ i, ∑ t, ‖x i t‖ ^ 2 = 1) (ny : ∀ i, ∑ t, ‖y i t‖ ^ 2 = 1)
    (hpos : 0 < d) [DecidableRel (crossSparse (overlapSquares x y) (4096*(d:ℝ)))] :
    let W := crossSparse (overlapSquares x y) (4096*(d:ℝ))
    ∃ a b L R D, ∃ w : Fin d → Fin d → ℂ, AdaptiveParameters x y a b W L R D ∧
      let K := adaptiveBranch a b W D
      instrumentComplete K w ∧
      ∀ (p q : Fin d → ℝ), (∀ i, 0 ≤ p i) → (∀ j, 0 ≤ q j) → Antitone p → Antitone q →
      ∀ (I : Type) [Fintype I] (M : I → Matrix (Fin d) (Fin d) ℂ),
      (∀ i, (M i).PosSemidef) → ∑ i, M i = 1 →
      ∀ (O : Type) [Fintype O] (V : Fin d → Fin d → Matrix O (Fin 2) ℂ),
      (∀ i j, (V i j)ᴴ * V i j = 1) → ∀ u, 0 ≤ u →
      readoutRisk (bornLaw (spectralState x p) K w V) (bornLaw (spectralState y q) K w V) u ≤
        2 * (∑ i, ∑ j, if W i j then principalRisk (adaptiveLeft W D i j)
          (adaptiveRight W D i j) (D i j) (p i) (q j) (V i j) u else 0) +
        12288*d*readoutRisk (testRow M (spectralState x p)) (testRow M (spectralState y q)) u := by
  intro W
  obtain ⟨a,b,L,R,D,w,g,hw,hw',hk⟩ := adaptive_instrument x y hx hy nx ny hpos
  obtain ⟨r,s,hr,hs,he⟩ := (adaptive_control x y hx hy nx ny hpos).2
  refine ⟨a,b,L,R,D,w,g,hk,?_⟩
  intro p q hp hq hd ht I fi M hm hn O fo V hv u hu
  obtain ⟨hA,hB⟩ := he p q hp hq hd ht I M hm hn u hu
  rw [born_resolve, born_resolve]
  refine (adaptive_reduction x y a b w p q W r s L R D V u _ hu hx hy hp hq hd ht hr hs
    g hw hw' hk hv hA hB).trans ?_
  apply add_le_add le_rfl
  exact le_of_eq (by ring)

end QuantumCommon
