import QuantumCommon.StripComplete
import QuantumCommon.DriftTwice

noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped ComplexOrder MatrixOrder

open Real

variable {p q x y r a b ℓ V C c B M γ w t f A l j X : ℝ}
  {n m : ℕ} {J : ℝ → ℝ → ℝ}

variable {u v ρ δ L U W P : ℝ} {z : ℝ → ℝ → ℝ}


theorem strip_reduction {G : ℝ × ℝ × ℝ → ℝ} {R : ℝ}
    (hp : 0 < p) (hp' : p < 1/2) (hq : 0 < q) (hq' : q < 1/2)
    (hx : 0 < x) (hy : 0 < y) (hu : x^2+y^2=1)
    (htie : arcTie p q x y u v ℓ a b r) (hV : V=bandLevel p q y a b r ℓ)
    (hR : 0 < R)
    (hG : driftExtension p q x y V r R (fun t f z => G (t,f,z)))
    (hC : ContDiffAt ℝ 2 G (V,V,r)) :
    ∃ F J, 0 ≤ F ∧ stripBounds p q x y r a b ℓ V F J := by
  obtain ⟨ρ,δ,L,U,C,W,hρ,hδ,hL,hU,hC',_,z,hz,hr,hs⟩ :=
    drift_smooth_shape hp hp' hq hq' hx hy hu htie hV hR hG hC
  exact ⟨_,_,by positivity,strip_complete hp hp' hq hq' hx hy hu htie hV
    hρ hδ hL hU hC' hz hr hs⟩

end QuantumCommon
