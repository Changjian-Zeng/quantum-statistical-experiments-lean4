import QuantumCommon.StripBounds
import QuantumCommon.ArcConclusion

noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped ComplexOrder MatrixOrder

open Real

variable {p q x y r a b ℓ V C c B M γ w t f A l j X : ℝ}
  {n m : ℕ} {J : ℝ → ℝ → ℝ}


set_option maxHeartbeats 1800000 in
theorem strip_comparison {u v F : ℝ}
    (hp : 0 < p) (hp' : p < 1/2) (hq : 0 < q) (hq' : q < 1/2)
    (hx : 0 < x) (hy : 0 < y) (hu : x^2+y^2=1)
    (htie : arcTie p q x y u v ℓ a b r) (hV : V=bandLevel p q y a b r ℓ)
    (hb : stripBounds p q x y r a b ℓ V F J) :
    arcComparison p q x y r a b ℓ V F := by
  have hv : 0 < V := hV.symm ▸ (arc_level hp hp' hq hq' htie).2.2
  obtain ⟨C,c,B,M,γ,W,P,hC,hc,hB,hM,hg,h⟩ := hb
  have hK := mul_pos (strip_multiple_pos hM hB C V) (exp_pos 1)
  refine ⟨_,γ,1/4,hK,hg,by norm_num,?_⟩
  intro δ hδ R
  obtain ⟨A,hA,hδ'⟩ := strip_attenuation hK hc hδ
  obtain ⟨W',P',hlim⟩ := strip_limits (W:=W) (P:=P) hv A C R
  refine ⟨A+R+1,W',P',by positivity,?_⟩
  intro n m w hm hn hmn hd hw hw' hP
  have hn' := hm.trans_le hmn
  have hw₀ : 0 < w := by linarith
  obtain ⟨hW,h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉⟩ := hlim hn hw hw' hP
  obtain ⟨hr,hio⟩ := h w hw hW
  have hg₀ := strip_margin hp hp' hq hq' hx hy hu htie hV hm hmn hd hw h₄ h₅
  obtain ⟨Z,hZ,hz⟩ := (hio n hn' h₁).1
  have ho := (hio m hm h₂).2
  refine ⟨Z,A*w,hZ,by positivity,?_,?_⟩
  · nlinarith [mul_le_mul_of_nonneg_left hw (Nat.cast_nonneg (α:=ℝ) R)]
  intro t ht ht' k hk
  have hf : stripInner V w ((n*V-n/w^2)/n) :=
    strip_inner (H:=0) (by positivity) (by positivity) (by linarith) le_rfl
  have ht₀ := strip_inner (by positivity : (0:ℝ)<n)
    (mul_le_mul_of_nonneg_left (min_le_left _ _) (by norm_num : (0:ℝ)≤1/4)) ht ht'
  exact strip_delivery hm hmn hn hd hw hv h₃ (by linarith) ht₀ hf hC hr hM hB
    (hz t ht ht' k hk) hg₀ ho hg hA h₆ h₇ h₈ h₉ hδ'

theorem strip_conclusion (X Y : Matrix (Fin 2) (Fin 2) ℂ)
    (hx : IsQuantumState X) (hy : IsQuantumState Y)
    (hX : X.PosDef) (hY : Y.PosDef) (hne : X * Y ≠ Y * X) :
    ∃ p q x y u v ℓ a b r : ℝ, 0 < p ∧ p < 1/2 ∧ 0 < q ∧ q < 1/2 ∧
    0 < x ∧ 0 < y ∧ x^2+y^2=1 ∧ arcBasis X Y p q x y ∧
    arcTie p q x y u v ℓ a b r ∧ arcRadius X Y = bandLevel p q y a b r ℓ ∧
    (∃ Z, arcCenter X Y Z a b (arcRadius X Y)) ∧
    ((∃ F J, 0 ≤ F ∧ stripBounds p q x y r a b ℓ (arcRadius X Y) F J) →
      arcBound X Y hx hy) := by
  obtain ⟨p,q,x,y,u,v,ℓ,a,b,r,hp,hp',hq,hq',hu,hv,hc,hxy,h,HL,hZ,hb⟩ :=
    arc_conclusion X Y hx hy hX hY hne
  refine ⟨p,q,x,y,u,v,ℓ,a,b,r,hp,hp',hq,hq',hu,hv,hc,hxy,h,HL,hZ,?_⟩
  rintro ⟨F,J,hF,hreg⟩
  exact hb ⟨F,hF,strip_comparison hp hp' hq hq' hu hv hc h HL hreg⟩

end QuantumCommon
