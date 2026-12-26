import QuantumCommon.UnequalCell
import QuantumCommon.AdaptiveInstrument
import QuantumCommon.AdaptiveSum
import QuantumCommon.PairJoint

noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped ComplexOrder MatrixOrder Kronecker
variable {k d a r : ℕ} {c : ℂ}

variable {F : Type} {δ : ℝ}

variable {O : Type} [Fintype O]

def principalRisk (s t : ℝ) (c : ℂ) (p q : ℝ) (V : Matrix O (Fin 2) ℂ) (u : ℝ) :=
  let U := V * pairColumn 1 (c / ((Real.sqrt s : ℂ) * (Real.sqrt t : ℂ)))
  readoutRisk (fun l => p * (s * ‖U l 0‖^2)) (fun l => q * (t * ‖U l 1‖^2)) u

theorem adaptive_reduction (x y a b w : Fin d → Fin d → ℂ)
    (p q : Fin d → ℝ) (W : Fin d → Fin d → Prop) [DecidableRel W]
    (r s : Fin d → Fin d) (L R D : Matrix (Fin d) (Fin d) ℂ)
    (V : Fin d → Fin d → Matrix O (Fin 2) ℂ) (u z : ℝ) (hu : 0 ≤ u)
    (hx : ∑ i, vecProj (x i) = 1) (hy : ∑ i, vecProj (y i) = 1)
    (hp : ∀ i, 0 ≤ p i) (hq : ∀ j, 0 ≤ q j) (hd : Antitone p) (he : Antitone q)
    (hr : ∀ i j, W i j ↔ j < r i) (hs : ∀ i j, W i j ↔ i < s j)
    (g : AdaptiveParameters x y a b W L R D)
    (hw : ∀ i k, k < i → star (w i) ⬝ᵥ x k = 0)
    (hw' : ∀ i j, W i j → star (w i) ⬝ᵥ y j = 0)
    (hk : instrumentComplete (adaptiveBranch a b W D) w)
    (hV : ∀ i j, (V i j)ᴴ * V i j = 1)
    (hA : ∑ i, min (p i) (u*q (r i)) ≤ z)
    (hB : ∑ j, min (p (s j)) (u*q j) ≤ z) :
    let K := adaptiveBranch a b W D
    readoutRisk (instrumentLaw x p K w V) (instrumentLaw y q K w V) u ≤
      2 * (∑ i, ∑ j, if W i j then principalRisk (adaptiveLeft W D i j)
        (adaptiveRight W D i j) (D i j) (p i) (q j) (V i j) u else 0) + 3/2 * z := by
  intro K
  obtain ⟨hl,ht,hl',ht',hc⟩ := adaptive_balance W D g.mass
  unfold instrumentLaw
  rw [risk_join]
  refine adaptive_sum W (adaptiveLeft W D) (adaptiveRight W D)
    (fun i j => principalRisk (adaptiveLeft W D i j) (adaptiveRight W D i j) (D i j)
        (p i) (q j) (V i j) u) _ (fun i => min (p i) (u*q (r i)))
    (fun j => min (p (s j)) (u*q j)) _ z
    (fun i => le_min (hp i) (mul_nonneg hu (hq _)))
    (fun j => le_min (hp _) (mul_nonneg hu (hq j))) hA hB
    (adaptive_rest x y p q W r w u hu hx hy hp hq hd he hr hw hw' (instrument_residual_le hk))
    hl' ht' ?_ ?_
  · intro i j hij
    have hn : 0 < d := Nat.zero_lt_of_lt i.isLt
    have h₀ : 0 < 1/(16*(d:ℝ)) := by positivity
    simp only [K, adaptiveBranch, unequalWeak, ite_eq_left hij]
    exact unequal_cell x y p q (a i) (b j) i j (s j) (r i) (V i j)
      (h₀.trans_le (hl i j)) (h₀.trans_le (ht i j)) (hc i j hij) (hV i j) hp hq
      (hd ((hs i j).mp hij).le) (he ((hr i j).mp hij).le)
      (prefix_energy x p (a i) hx hp hd (g.na i) i
        fun l h => by rw [Matrix.star_dotProduct,g.ax l i h,star_zero])
      (prefix_energy x p (b j) hx hp hd (g.nb j) (s j)
        fun l h => by rw [Matrix.star_dotProduct,g.bx l j ((hs l j).mpr h),star_zero])
      (prefix_energy y q (a i) hy hq he (g.na i) (r i)
        fun l h => g.ay i l ((hr i l).mpr h))
      (prefix_energy y q (b j) hy hq he (g.nb j) j
        fun l h => by rw [Matrix.star_dotProduct,g.by' l j h,star_zero]) u hu
  · intro i j hij
    simp [K,adaptiveBranch,unequalWeak,hij,branchLaw,readoutRisk]

end QuantumCommon
