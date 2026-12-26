import QuantumCommon.StripExtension
import QuantumCommon.StripReduction

noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped ComplexOrder MatrixOrder

open Real

variable {p q x y r a b ℓ V C c B M γ w t f A l j X : ℝ}
  {n m : ℕ} {J : ℝ → ℝ → ℝ}

variable {u v ρ δ L U W P : ℝ} {z : ℝ → ℝ → ℝ}


theorem strip_unconditional
    (hp : 0 < p) (hp' : p < 1/2) (hq : 0 < q) (hq' : q < 1/2)
    (hx : 0 < x) (hy : 0 < y) (hu : x^2+y^2=1)
    (htie : arcTie p q x y u v ℓ a b r) (hV : V=bandLevel p q y a b r ℓ) :
    ∃ F J, 0 ≤ F ∧ stripBounds p q x y r a b ℓ V F J := by
  obtain ⟨R,hR,hG,hC⟩ := strip_extension hp hp' hq hq' hx hy hu htie hV
  exact strip_reduction (G:=stripLift p q x y) hp hp' hq hq' hx hy hu htie hV hR hG hC

theorem qubit_window_bound (X Y : Matrix (Fin 2) (Fin 2) ℂ)
    (hx : IsQuantumState X) (hy : IsQuantumState Y)
    (hX : X.PosDef) (hY : Y.PosDef) (hne : X * Y ≠ Y * X) :
    arcBound X Y hx hy := by
  obtain ⟨p,q,x,y,u,v,ℓ,a,b,r,hp,hp',hq,hq',hu,hv,hc,_,h,hL,_,hb⟩ :=
    strip_conclusion X Y hx hy hX hY hne
  exact hb (strip_unconditional hp hp' hq hq' hu hv hc h hL)

end QuantumCommon
