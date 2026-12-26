import QuantumCommon.ArcUniformRank
import QuantumCommon.ArcComparison

noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped ComplexOrder MatrixOrder

open Real


def arcBound (X Y : Matrix (Fin 2) (Fin 2) ℂ) (hx : IsQuantumState X)
    (hy : IsQuantumState Y) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (n m k : ℕ) (d : ℝ), m ≤ n → (m:ℝ)+d=n → 1 ≤ k →
    ∀ ε : Bool → ℝ, (∀ i, 0 ≤ ε i) → (∀ i, ε i ≤ exp (-(n:ℝ)*arcRadius X Y)) →
    spinOriginal X Y hx hy n m k ε →
    C * min (√(n/(1+d))) (n/(1+d)^3) ≤ (k:ℝ)

set_option maxHeartbeats 2000000 in
theorem arc_conclusion (X Y : Matrix (Fin 2) (Fin 2) ℂ)
    (hx : IsQuantumState X) (hy : IsQuantumState Y)
    (hX : X.PosDef) (hY : Y.PosDef) (hne : X * Y ≠ Y * X) :
    ∃ p q x y u v ℓ a b r : ℝ, 0 < p ∧ p < 1/2 ∧ 0 < q ∧ q < 1/2 ∧
    0 < x ∧ 0 < y ∧ x^2+y^2=1 ∧ arcBasis X Y p q x y ∧
    arcTie p q x y u v ℓ a b r ∧ arcRadius X Y = bandLevel p q y a b r ℓ ∧
    (∃ Z, arcCenter X Y Z a b (arcRadius X Y)) ∧
    ((∃ F : ℝ, 0 ≤ F ∧ arcComparison p q x y r a b ℓ (arcRadius X Y) F) →
      arcBound X Y hx hy) := by
  obtain ⟨p,q,x,y,u,v,ℓ,a,b,r,hp,hp',hq,hq',hu,hv,hc,hxy,h,HL,hZ,hrank⟩ :=
    arc_uniform_rank X Y hx hy hX hY hne
  refine ⟨p,q,x,y,u,v,ℓ,a,b,r,hp,hp',hq,hq',hu,hv,hc,hxy,h,HL,hZ,?_⟩
  rintro ⟨F,hF,K,γ,α,hK,hg,ha,hcompare⟩
  obtain ⟨L,hL,hr⟩ := hrank F hF
  let c := L/(4*K)
  have hc' : 0 < c := by unfold c;positivity
  obtain ⟨R,W,P,hW,hP,ht⟩ := hr γ 1 α c hg zero_lt_one ha hc'
  obtain ⟨S,W₀,P₀,hS,hc₀⟩ := hcompare (L/16) (by positivity) R
  let D := max W W₀
  let Q := max P P₀
  have hD := hW.trans (le_max_left W W₀)
  have hp₀ : 0 < P := by linarith
  have hQ : 0 < Q := hp₀.trans_le (le_max_left _ _)
  let C := min (1/2) (bandConstant D S c Q)
  have hC : 0 < C := lt_min (by norm_num) (band_constant_pos hD hS hc' hQ)
  refine ⟨C,hC,?_⟩
  intro n m k d hmn he hk ε hε hT hfull
  have hd : 0 ≤ d := by linarith [show (m:ℝ) ≤ n by exact_mod_cast hmn]
  have hmin : 0 ≤ min (√((n:ℝ)/(1+d))) (n/(1+d)^3) := by positivity
  by_cases htiny : n ≤ 2*d+1
  · have ht₁ : (n:ℝ)/(1+d)^3 ≤ 2 := by
      rw [div_le_iff₀ (by positivity)]
      have hstep := pow_le_pow_right₀ (show (1:ℝ) ≤ 1+d by linarith) (by decide : 1 ≤ 3)
      rw [pow_one] at hstep
      linarith only [htiny,hstep]
    exact (mul_le_mul (min_le_left _ _) ((min_le_right _ _).trans ht₁)
      hmin (by norm_num : (0:ℝ) ≤ 1/2)).trans (by rw [show (1:ℝ)/2*2=1 by norm_num]; exact_mod_cast hk)
  have hm : 0 < m := by
    by_contra hn
    have : m=0 := by omega
    rw [this,Nat.cast_zero] at he
    linarith
  have hn : n ≤ 2*m := by exact_mod_cast (show (n:ℝ) ≤ 2*m by linarith)
  let w := D*(1+d)
  have hw : D ≤ w := le_mul_of_one_le_right (by linarith : 0 ≤ D) (by linarith)
  have hw' : 1 ≤ w := hD.trans hw
  have hd' : d ≤ w := by
    have hh : 1+d ≤ w := le_mul_of_one_le_left (by positivity) hD
    linarith
  apply le_trans (mul_le_mul_of_nonneg_right (min_le_right _ _) hmin)
  by_cases hbig : Q < n/w^3
  · apply le_trans (mul_le_mul_of_nonneg_right (arc_smaller hD hp₀ (le_max_left P P₀)) hmin)
    refine ht n m k d w D S hm hn he hd hd' ((le_max_left _ _).trans hw) hD hS le_rfl hk
      (fun _ => ?_) ε hε (by simpa only [neg_mul] using hT) hfull
    exact (arc_compare_iff hL hK).mp
      (hc₀ n m w hm hn hmn (by linarith) hw' ((le_max_right _ _).trans hw)
        ((le_max_right _ _).trans_lt hbig))
  · exact arc_short (by positivity) hd (by linarith : 0 < w) hD le_rfl hQ hk (le_of_not_gt hbig)

end QuantumCommon
