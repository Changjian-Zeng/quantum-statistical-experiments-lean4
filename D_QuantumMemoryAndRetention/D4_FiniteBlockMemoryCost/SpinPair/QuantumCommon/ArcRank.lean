import QuantumCommon.ArcQuantum
import QuantumCommon.ArcFixedRank

noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped ComplexOrder MatrixOrder

open Real

set_option maxHeartbeats 1500000 in
theorem arc_rank (X Y : Matrix (Fin 2) (Fin 2) ℂ)
    (hx : IsQuantumState X) (hy : IsQuantumState Y)
    (hX : X.PosDef) (hY : Y.PosDef) (hne : X * Y ≠ Y * X) :
    ∃ p q x y u v ℓ a b r : ℝ, 0 < p ∧ p < 1/2 ∧ 0 < q ∧ q < 1/2 ∧
    0 < x ∧ 0 < y ∧ x^2+y^2=1 ∧ arcBasis X Y p q x y ∧
    arcTie p q x y u v ℓ a b r ∧ arcRadius X Y = bandLevel p q y a b r ℓ ∧
    (∃ Z, arcCenter X Y Z a b (arcRadius X Y)) ∧
    ∀ η γ κ α₀ c B : ℝ, 0 < η → 0 < γ → 0 < κ → α₀ < 1/2 → 0 < c → 0 ≤ B →
    ∃ (L M : ℝ) (R : ℕ) (P : ℝ), 0 < L ∧ 0 < M ∧ 16384 ≤ P ∧
    ∀ (n m k : ℕ) (d w D s : ℝ),
    0 < m → n ≤ 2*m → (m:ℝ)+d=n → 0 ≤ d → d ≤ w → 1 ≤ w →
    1 ≤ D → 0 < s → w ≤ D*(1+d) → 1 ≤ k →
    let H := 1/4 * min (n/w^2) (Real.sqrt (n*w))
    let T := n*arcRadius X Y
    (P < n/w^3 → bandScalarTests n m p q x y η L M γ κ α₀ w H (T-n/w^2) s c T
      (bandWidth a b ℓ w) B R) →
    ∀ ε : Bool → ℝ, (∀ i, 0 ≤ ε i) → (∀ i, ε i ≤ exp (-T)) →
    spinOriginal X Y hx hy n m k ε →
      bandConstant D s c P * min (Real.sqrt (n/(1+d))) (n/(1+d)^3) ≤ (k:ℝ) := by
  obtain ⟨p,q,x,y,u,v,ℓ,a,b,r,hp,hp',hq,hq',hu,hv,hc,hxy,h,HL,hZ⟩ :=
    arc_quantum X Y hx hy hX hY hne
  refine ⟨p,q,x,y,u,v,ℓ,a,b,r,hp,hp',hq,hq',hu,hv,hc,hxy,h,HL,hZ,?_⟩
  rw [HL]
  exact arc_fixed_rank X Y hx hy hp hp' hq hq' hu hv hc hxy h

end QuantumCommon
