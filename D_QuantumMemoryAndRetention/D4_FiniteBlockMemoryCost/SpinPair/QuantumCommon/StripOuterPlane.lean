import QuantumCommon.StripOutput
import QuantumCommon.SourceDual

noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped ComplexOrder MatrixOrder

open Real

variable {p q x y r a b ℓ V C c B M γ w t f A l j X : ℝ}
  {n m : ℕ} {J : ℝ → ℝ → ℝ}


theorem strip_outer_distance {δ : ℝ} (hm : 0 < m) (k : Fin (m/2+1))
    (hδ : 0 < δ) (hk : δ ≤ |(k.val:ℝ)/m-r|) :
    δ^2*m ≤ ((k.val:ℝ)-m*r)^2/m := by
  have hm' : (0:ℝ) < m := by positivity
  have h := pow_le_pow_left₀ hδ.le hk 2
  rw [sq_abs,show (k.val:ℝ)/m-r=(k.val-m*r)/m by field_simp,div_pow] at h
  rw [le_div_iff₀ hm']
  rw [le_div_iff₀ (by positivity)] at h
  linarith

def stripLossBase (a b δ : ℝ) := (a+b)*δ^2/2

set_option maxHeartbeats 1200000 in
theorem strip_outer_plane {u v μ δ : ℝ} (k : Fin (m/2+1))
    (hp : 0 < p) (hp' : p < 1/2) (hq : 0 < q) (hq' : q < 1/2)
    (htie : arcTie p q x y u v ℓ a b r) (hV : V=bandLevel p q y a b r ℓ)
    (hm : 0 < m) (hμ : 0 < μ) (hδ : 0 < δ)
    (ht : t ≤ m*V) (hf : f ≤ m*V) (hk : δ ≤ |(k.val:ℝ)/m-r|) :
    (μ*ℓ)*targetReach p m k t + μ*targetReach q m k f -
      μ*(targetRoot y ℓ-stripLossBase a b δ)*(m-2*k.val:ℕ) ≤
      μ*((a+b)*log (√(π/8)/√(r/4))) - μ*stripLossBase a b δ*m := by
  obtain ⟨_,_,_,_,_,_,ha,hb,hr,hr',h₁,h₂,h₃,_⟩ := htie
  have he := source_dual_linear k hm hp hp' hq hq' hr hr' ha hb h₁ h₂ h₃
    (le_refl (targetReach p m k t)) (le_refl (targetReach q m k f))
  have hz : V*(a+b)=sourceLine p q r a b (targetRoot y ℓ) := by
    rw [hV,bandLevel,div_mul_cancel₀ _ (add_pos ha hb).ne']
  rw [← hz] at he
  have hd := strip_outer_distance hm k hδ hk
  have hh : ((m-2*k.val:ℕ):ℝ) ≤ m := by exact_mod_cast Nat.sub_le m (2*k.val)
  have hm₀ : 0 ≤ stripLossBase a b δ := by unfold stripLossBase; positivity
  have he' := mul_le_mul_of_nonneg_left hh hm₀
  have h₄ := mul_le_mul_of_nonneg_left hd (add_pos ha hb).le
  have h₅ := mul_le_mul_of_nonneg_left ht ha.le
  have h₆ := mul_le_mul_of_nonneg_left hf hb.le
  unfold stripLossBase at he' ⊢
  linear_combination μ*he + μ*he' + μ*h₄ + μ*h₅ + μ*h₆

end QuantumCommon
