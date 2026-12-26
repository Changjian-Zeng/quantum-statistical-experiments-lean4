import QuantumCommon.ArcUniformFixed
import QuantumCommon.ArcShort

noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped ComplexOrder MatrixOrder

open Real

set_option maxHeartbeats 1600000 in
theorem arc_uniform_rank (X Y : Matrix (Fin 2) (Fin 2) ℂ)
    (hx : IsQuantumState X) (hy : IsQuantumState Y)
    (hX : X.PosDef) (hY : Y.PosDef) (hne : X * Y ≠ Y * X) :
    ∃ p q x y u v ℓ a b r : ℝ, 0 < p ∧ p < 1/2 ∧ 0 < q ∧ q < 1/2 ∧
    0 < x ∧ 0 < y ∧ x^2+y^2=1 ∧ arcBasis X Y p q x y ∧
    arcTie p q x y u v ℓ a b r ∧ arcRadius X Y = bandLevel p q y a b r ℓ ∧
    (∃ Z, arcCenter X Y Z a b (arcRadius X Y)) ∧
    ∀ F : ℝ, 0 ≤ F →
    ∃ L : ℝ, 0 < L ∧ ∀ γ κ α₀ c : ℝ, 0 < γ → 0 < κ → α₀ < 1/2 → 0 < c →
    ∃ (R : ℕ) (W P : ℝ), 1 ≤ W ∧ 16384 ≤ P ∧
    ∀ (n m k : ℕ) (d w D s : ℝ),
    0 < m → n ≤ 2*m → (m:ℝ)+d=n → 0 ≤ d → d ≤ w → W ≤ w →
    1 ≤ D → 0 < s → w ≤ D*(1+d) → 1 ≤ k →
    let H := 1/4 * min (n/w^2) (Real.sqrt (n*w))
    let T := n*arcRadius X Y
    (P < n/w^3 → arcTail n m p q x y r F L γ κ α₀ w H s c T
      (bandWidth a b ℓ w) R) →
    ∀ ε : Bool → ℝ, (∀ i, 0 ≤ ε i) → (∀ i, ε i ≤ exp (-T)) →
    spinOriginal X Y hx hy n m k ε →
      bandConstant D s c P * min (Real.sqrt (n/(1+d))) (n/(1+d)^3) ≤ (k:ℝ) := by
  obtain ⟨p,q,x,y,u,v,ℓ,a,b,r,hp,hp',hq,hq',hu,hv,hc,hxy,h,HL,hZ⟩ :=
    arc_quantum X Y hx hy hX hY hne
  refine ⟨p,q,x,y,u,v,ℓ,a,b,r,hp,hp',hq,hq',hu,hv,hc,hxy,h,HL,hZ,?_⟩
  intro F _hF
  obtain ⟨hη,_,hB⟩ := arc_constants (D:=F) hp hp' hq hq' hu hv hc h
  obtain ⟨L,M,hL,_,hplan⟩ := arc_uniform_fixed X Y hx hy hp hp' hq hq' hu hv hc hxy h _ _ hη hB.le
  refine ⟨L,hL,?_⟩
  intro γ κ α₀ c hg hk ha hpos
  obtain ⟨R,P,hP,hr⟩ := hplan γ κ α₀ c hg hk ha hpos
  rw [← HL] at hr
  obtain ⟨W,Q,hW,hQ,hcut⟩ := arc_threshold (R:=R) (D:=F) (M:=M)
    hp hp' hq hq' hu hv hc h hpos hL
  refine ⟨R,W,max P Q,hW,hP.trans (le_max_left _ _),?_⟩
  intro n m k d w D s hm hn he hd hd' hw hD hs hwd hk' H T ht ε hε hT hfull
  have hw₁ := hW.trans hw
  have hP' : 0 < P := by linarith
  by_cases hlarge : max P Q < n/w^3
  · have h₁ := (le_max_right _ _).trans_lt hlarge
    have hmn : m ≤ n := by exact_mod_cast (show (m:ℝ) ≤ n by linarith)
    have hH : H ≤ n/w^2 := by
      unfold H
      linarith [min_le_left ((n:ℝ)/w^2) (√(n*w)),show (0:ℝ) ≤ n/w^2 by positivity]
    have htop := hcut (hm.trans_le hmn) hw h₁
      (show T=n*bandLevel p q y a b r ℓ by unfold T;rw [HL]) hH (ht hlarge)
    have hbase := hr n m k d w D s hm hn he hd hd' hw₁ hD hs hwd hk'
      (fun _ => htop) ε hε hT hfull
    exact (mul_le_mul_of_nonneg_right (arc_smaller hD hP' (le_max_left _ _))
      (by positivity)).trans hbase
  · exact arc_short (by positivity) hd (by linarith) hD hwd
      (lt_of_lt_of_le hP' (le_max_left _ _)) hk' (le_of_not_gt hlarge)

end QuantumCommon
