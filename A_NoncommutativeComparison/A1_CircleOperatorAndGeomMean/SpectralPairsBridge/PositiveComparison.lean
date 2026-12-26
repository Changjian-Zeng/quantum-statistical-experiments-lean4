import AllCharts
import CommutingCurve
noncomputable section
namespace SpectralPairs
open Matrix Filter Topology
open scoped MatrixOrder ComplexOrder

variable {m d n k : ℕ} {A B : Mat m} {C D : Mat d} {X : Mat n} {Y : Mat k}
    {b : Fin n → ℝ} {c : Fin k → ℝ}

theorem stable_commuting {I : Type} [Fintype I] (p : Support A B X b)
    (hp : MomentChart p I) (h : Commute X (diagReal b)) : StableMass p := by
  obtain ⟨w,y,_,hy,e⟩ := commuting_curve p h
  exact stable_chart p hp w y hy e

theorem positive_three (p : Support A B X b) (q : Support C D Y c)
    (hn : n ≤ 3) (hk : k ≤ 3)
    {l r : ℝ} (hl : 0 ≤ l) (hr : l < r)
    (h : ∀ u ∈ Set.Ioo l r, u ≠ 1 → divergence p u = divergence q u) :
    Both A B C D := by
  obtain ⟨_,_,s,es,gs⟩ := small_chart p hn
  obtain ⟨_,_,t,et,gt⟩ := small_chart q hk
  apply chart_comparison s t hn hk gs gt (stable_commuting s gs) (stable_commuting t gt) hl hr
  rwa [es,et]

end SpectralPairs
