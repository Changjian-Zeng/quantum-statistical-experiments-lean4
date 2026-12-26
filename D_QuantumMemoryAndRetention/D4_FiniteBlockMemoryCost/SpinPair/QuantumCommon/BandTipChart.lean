import QuantumCommon.BandSupport

noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped ComplexOrder MatrixOrder

open Real

def bandTipChart (n m : ℕ) (p q x y η L M γ κ α₀ w H z s c T g : ℝ) (R : ℕ) : Prop :=
  R ≤ ⌊(n:ℝ)/w^2/2⌋₊ ∧
  ∃ Z v d a K : ℝ,
    √((n:ℝ)*w) ≤ Z ∧ Z+√((n:ℝ)*w) ≤ (n:ℝ)/2 ∧
    z ≤ T-(n:ℝ)/w^2 ∧ v ≤ T-(n:ℝ)/w^2 ∧
    spinSlope p ≤ d ∧ spinSlope q ≤ d ∧ 0 ≤ a ∧ a+R ≤ s*w ∧ 32*K ≤ w ∧
    (∀ b : Fin (n/2+1), |(b.val:ℝ)-Z| ≤ √((n:ℝ)*w) →
      bandFits n b p w (z-H) z ∧ bandFits n b q w v v) ∧
    ∀ t : ℝ, z-H ≤ t → t ≤ z →
    ∃ A J α : ℝ, J ≤ K/w^3 ∧ (√((n:ℝ)/w^3))⁻¹ * exp (-(n:ℝ)*J) ≤ A ∧ α ≤ α₀ ∧
      (∀ b : Fin (n/2+1), |(b.val:ℝ)-Z| ≤ √((n:ℝ)*w) →
        ∀ i j : ℕ, bandZone n b p w d t i → bandZone n b q w d v j →
          bandSpot x y η L M w c A (n-2*b.val) i j) ∧
      bandTips m p q x y t v a A (c/4*A) (κ*A) α γ √((m:ℝ)*w) g R ⌊(n:ℝ)/w^2/2⌋₊

theorem band_tip_chart {n m R : ℕ} {p q x y η L M γ κ α₀ w H z s c T g : ℝ}
    (hp : 0 < p) (hp' : p < 1/2) (hq : 0 < q) (hq' : q < 1/2)
    (hx : 0 < x) (hy : 0 < y) (hu : x^2+y^2=1)
    (hm : bandSupport m p q x y (T-(n:ℝ)/w^2) g ⌊(n:ℝ)/w^2/2⌋₊)
    (h : bandTipChart n m p q x y η L M γ κ α₀ w H z s c T g R) :
    bandChart n m p q x y η L M γ κ α₀ w H z s c T R := by
  obtain ⟨hR,Z,v,d,a,K,hZ,hZ',hz,hv,hpK,hqK,h₀,h₁,hK,hfit,h⟩ := h
  refine ⟨Z,v,d,a,K,hZ,hZ',hz,hv,hpK,hqK,h₀,h₁,hK,hfit,?_⟩
  intro t ht ht'
  obtain ⟨A,J,α,hJ,hA,hα,hspot,htips⟩ := h t ht ht'
  exact ⟨A,J,α,hJ,hA,hα,hspot,target_windows hx hy hu (spin_slope_pos hp hp')
    (spin_slope_pos hq hq') (band_tips hm.1 h₀ hR (ht'.trans hz) hv hm.2 htips)⟩

end QuantumCommon
