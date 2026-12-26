import QuantumCommon.ArcIdentity

noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped ComplexOrder MatrixOrder

open Real

variable {p q c s u v ℓ a b r z i j : ℝ}

theorem arc_loss (hp : 0 < p) (hp' : p < 1/2) (hq : 0 < q) (hq' : q < 1/2)
    (h : arcTie p q c s u v ℓ a b r) (hz : 0 < z) (hz' : z ≤ 1/2)
    (hi : i^2+j^2=1) :
    bandLevel p q s a b r ℓ + (z-r)^2/4 + (1-2*z)*spinSlope r*(u*j-v*i)^2 ≤
      max (arcEnergy p z i) (arcEnergy q z (s*j-c*i)) := by
  have he := arc_identity hp hp' hq hq' h hz (by linarith) hi
  obtain ⟨_,_,_,_,_,_,ha,hb,hr,hr',_⟩ := h
  calc
    _ ≤ bandLevel p q s a b r ℓ + spinDiv z r + (1-2*z)*spinSlope r*(u*j-v*i)^2 :=
      add_le_add_left (add_le_add_right (arc_div hz (by linarith) hr (by linarith)) _) _
    _ ≤ _ := by
      apply le_of_mul_le_mul_left _ (add_pos ha hb)
      rw [← he,add_mul]
      exact add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) ha.le)
        (mul_le_mul_of_nonneg_left (le_max_right _ _) hb.le)

def arcValues (p q c s : ℝ) : Set ℝ :=
  {l | ∃ z i j : ℝ, 0 < z ∧ z ≤ 1/2 ∧ i^2+j^2=1 ∧
    l = max (arcEnergy p z i) (arcEnergy q z (s*j-c*i))}

theorem arc_minimax (hp : 0 < p) (hp' : p < 1/2) (hq : 0 < q) (hq' : q < 1/2)
    (h : arcTie p q c s u v ℓ a b r) :
    IsLeast (arcValues p q c s) (bandLevel p q s a b r ℓ) ∧
    ∀ z i j : ℝ, 0 < z → z ≤ 1/2 → i^2+j^2=1 →
      max (arcEnergy p z i) (arcEnergy q z (s*j-c*i)) ≤ bandLevel p q s a b r ℓ →
        z = r ∧ u*j = v*i := by
  obtain ⟨h₁,h₂,_⟩ := arc_level hp hp' hq hq' h
  have ht := h
  obtain ⟨_,_,_,hv,_,_,_,_,hr,hr',_⟩ := ht
  have hs := spin_slope_pos hr hr'
  constructor
  · refine ⟨⟨r,u,v,hr,hr'.le,hv,by rw [h₁,h₂,max_self]⟩,?_⟩
    rintro l ⟨z,i,j,hz,hz',hi,rfl⟩
    have ht := arc_loss hp hp' hq hq' h hz hz' hi
    linarith only [ht,sq_nonneg (z-r),mul_nonneg
      (mul_nonneg (show 0 ≤ 1-2*z by linarith) hs.le) (sq_nonneg (u*j-v*i))]
  · intro z i j hz hz' hi hm
    have ht := (arc_loss hp hp' hq hq' h hz hz' hi).trans hm
    have hpos : 0 ≤ (1-2*z)*spinSlope r := mul_nonneg (by linarith) hs.le
    have he : z=r := by
      by_contra hn
      linarith only [ht,mul_nonneg hpos (sq_nonneg (u*j-v*i)),sq_pos_of_ne_zero (sub_ne_zero.mpr hn)]
    subst z
    refine ⟨rfl,?_⟩
    by_contra hn
    have hn' : 0 < (1-2*r)*spinSlope r*(u*j-v*i)^2 :=
      mul_pos (mul_pos (by linarith) hs) (sq_pos_of_ne_zero (sub_ne_zero.mpr hn))
    linarith [sq_nonneg (r-r)]

end QuantumCommon
