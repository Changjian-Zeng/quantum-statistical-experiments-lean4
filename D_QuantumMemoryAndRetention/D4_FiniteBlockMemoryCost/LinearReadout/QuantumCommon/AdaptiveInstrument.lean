import QuantumCommon.UnequalInstrument
import QuantumCommon.AdaptiveParameters

noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped ComplexOrder MatrixOrder Kronecker
variable {k d a r : ℕ} {c : ℂ}

variable {F : Type} {δ : ℝ}

def adaptiveBranch (a b : Fin d → Fin d → ℂ)
    (W : Fin d → Fin d → Prop) [DecidableRel W] (D : Matrix (Fin d) (Fin d) ℂ) :=
  unequalWeak a b W (adaptiveLeft W D) (adaptiveRight W D) D

/-- The two flags alone determine the branches, including the one-dimensional remainder. -/
theorem adaptive_instrument (x y : Fin d → Fin d → ℂ)
    (hx : ∑ i, vecProj (x i) = 1) (hy : ∑ i, vecProj (y i) = 1)
    (nx : ∀ i, ∑ t, ‖x i t‖ ^ 2 = 1) (ny : ∀ i, ∑ t, ‖y i t‖ ^ 2 = 1)
    (hpos : 0 < d) [DecidableRel (crossSparse (overlapSquares x y) (4096*(d:ℝ)))] :
    let W := crossSparse (overlapSquares x y) (4096*(d:ℝ))
    ∃ a b L R D, ∃ w : Fin d → Fin d → ℂ, AdaptiveParameters x y a b W L R D ∧
      (∀ i p, p < i → star (w i) ⬝ᵥ x p = 0) ∧
      (∀ i j, W i j → star (w i) ⬝ᵥ y j = 0) ∧
      instrumentComplete (adaptiveBranch a b W D) w := by
  intro W
  have hd : ∀ i j p q, i ≤ p → j ≤ q → W p q → W i j :=
    cross_sparse_down _ _ (fun _ _ => sq_nonneg _) (by positivity)
  have hm := (adaptive_control x y hx hy nx ny hpos).1
  obtain ⟨a,b,L,R,D,g⟩ := adaptive_parameters x y W hx hy nx ny hd hm
  obtain ⟨hl,hr,hl',hr',hc⟩ := adaptive_balance W D g.mass
  obtain ⟨w,hx',hy',hk⟩ := unequal_instrument x y a b W (adaptiveLeft W D) (adaptiveRight W D)
    D hd g.ax g.by' g.ay g.bx g.dual hx g.fa g.fb hl' hr' hc
    (fun i j _ => lt_of_lt_of_le (by positivity) (hl i j))
    (fun i j _ => lt_of_lt_of_le (by positivity) (hr i j))
  exact ⟨a,b,L,R,D,w,g,hx',hy',hk⟩

theorem adaptive_rest (x y : Fin d → Fin d → ℂ)
    (p q : Fin d → ℝ) (W : Fin d → Fin d → Prop) (r : Fin d → Fin d)
    (w : Fin d → Fin d → ℂ) (u : ℝ) (hu : 0 ≤ u)
    (hx : ∑ i, vecProj (x i) = 1) (hy : ∑ i, vecProj (y i) = 1)
    (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i) (hd : Antitone p) (he : Antitone q)
    (hr : ∀ i j, W i j ↔ j < r i)
    (hw : ∀ i k, k < i → star (w i) ⬝ᵥ x k = 0)
    (hw' : ∀ i j, W i j → star (w i) ⬝ᵥ y j = 0)
    (hs : ∑ i, vecProj (w i) ≤ 1) :
    readoutRisk (fun i => prefixEnergy x p (w i)) (fun i => prefixEnergy y q (w i)) u ≤
      ∑ i, min (p i) (u*q (r i)) := by
  refine Finset.sum_le_sum fun i _ => min_le_min ?_ (mul_le_mul_of_nonneg_left ?_ hu)
  · exact prefix_energy x p (w i) hx hp hd (prefix_vec_bound w hs i) i (hw i)
  · exact prefix_energy y q (w i) hy hq he (prefix_vec_bound w hs i) (r i)
      (fun j h => hw' i j ((hr i j).mpr h))

end QuantumCommon
