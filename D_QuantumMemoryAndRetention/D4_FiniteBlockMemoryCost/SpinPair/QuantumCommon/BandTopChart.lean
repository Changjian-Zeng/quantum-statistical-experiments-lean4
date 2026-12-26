import QuantumCommon.BandTop

noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped ComplexOrder MatrixOrder

open Real

def bandTopChart (n m : ℕ) (p q x y η L M γ κ α₀ w H z s c T g B : ℝ) (R : ℕ) : Prop :=
  R ≤ ⌊(n:ℝ)/w^2/2⌋₊ ∧
  ∃ Z v d a K : ℝ,
    √((n:ℝ)*w) ≤ Z ∧ Z+√((n:ℝ)*w) ≤ (n:ℝ)/2 ∧
    z ≤ T-(n:ℝ)/w^2 ∧ v ≤ T-(n:ℝ)/w^2 ∧
    spinSlope p ≤ d ∧ spinSlope q ≤ d ∧ 0 ≤ a ∧ a+R ≤ s*w ∧ 32*K ≤ w ∧
    ∀ t : ℝ, z-H ≤ t → t ≤ z →
    ∃ A J α : ℝ, J ≤ K/w^3 ∧ (√((n:ℝ)/w^3))⁻¹ * exp (-(n:ℝ)*J) ≤ A ∧ α ≤ α₀ ∧
      (∀ b : Fin (n/2+1), |(b.val:ℝ)-Z| ≤ √((n:ℝ)*w) →
        phaseTop x y η (spinSlope p) (spinSlope q) B M L (n-2*b.val)
          (spinEnergy p n b.val) (spinEnergy q n b.val) w d t v c A) ∧
      bandTips m p q x y t v a A (c/4*A) (κ*A) α γ √((m:ℝ)*w) g R ⌊(n:ℝ)/w^2/2⌋₊

theorem band_top_chart {p q x y η B L : ℝ}
    (hx : 0 < x) (hy : 0 < y) (hu : x^2+y^2=1) (hη : 0 < η)
    (hp : 0 < spinSlope p) (hq : 0 < spinSlope q) (hB : 0 ≤ B) (hL : 0 < L) (M : ℝ) :
    ∃ U V : ℝ, 0 < U ∧ 0 < V ∧
    ∀ {n m R : ℕ} {γ κ α₀ w H z s c T g : ℝ}, 0 ≤ H → 0 ≤ w →
    bandTopChart n m p q x y η U V γ κ α₀ w H z s c T g B R →
    bandTipChart n m p q x y η L M γ κ α₀ w H z s c T g R := by
  obtain ⟨U,V,hU,hV,htop⟩ := band_top hx hy hu hη hp hq hB hL M
  refine ⟨U,V,hU,hV,?_⟩
  intro n m R γ κ α₀ w H z s c T g hH hw h
  obtain ⟨hR,Z,v,d,a,K,hZ,hZ',hz,hv,hpK,hqK,h₀,h₁,hK,h⟩ := h
  refine ⟨hR,Z,v,d,a,K,hZ,hZ',hz,hv,hpK,hqK,h₀,h₁,hK,?_,?_⟩
  · intro b hb
    have hl := sub_le_self z hH
    obtain ⟨_,_,_,_,_,_,f,_⟩ := h (z-H) le_rfl hl
    obtain ⟨_,_,_,_,_,_,g,_⟩ := h z hl le_rfl
    exact ⟨⟨(htop hpK hw (f b hb)).1.1,(htop hpK hw (g b hb)).1.2⟩,
      (htop hpK hw (g b hb)).2.1⟩
  · intro t ht ht'
    obtain ⟨A,J,α,hJ,hA,hα,hspot,htips⟩ := h t ht ht'
    exact ⟨A,J,α,hJ,hA,hα,fun b hb i j hi hj =>
      (htop hpK hw (hspot b hb)).2.2 i j hi.2 hj.2,htips⟩

end QuantumCommon
