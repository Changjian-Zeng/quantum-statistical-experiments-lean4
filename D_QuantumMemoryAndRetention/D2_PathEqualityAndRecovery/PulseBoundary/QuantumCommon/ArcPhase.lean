import QuantumCommon.ArcWidth
import QuantumCommon.BandCap

noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped ComplexOrder MatrixOrder

open Real

variable {p q c s u v ℓ a b r z i j : ℝ}


def arcBand (p q r u v a b R : ℝ) :=
  max (spinSlope p) (spinSlope q) * √(arcUpper p r u v a b * (1+R^2))

set_option maxHeartbeats 1700000 in
theorem arc_phase {n : ℕ} (k : Fin (n/2+1)) {t f δ w R M L C : ℝ}
    (hp : 0 < p) (hp' : p < 1/2) (hq : 0 < q) (hq' : q < 1/2)
    (hc : 0 < c) (hs : 0 < s) (huv : c^2+s^2=1)
    (h : arcTie p q c s u v ℓ a b r)
    (hn : 0 < n) (hδ : 0 < δ) (hw : 1 ≤ w) (hC : 0 < C)
    (hl : δ ≤ (k.val:ℝ)/n) (hr : (k.val:ℝ)/n ≤ 1/2-δ)
    (hz : |(k.val:ℝ)/n-r| ≤ R/w)
    (he : 2*(1+R) < arcRange p q c s u v r*w)
    (ho : 4*sourceOffset δ ≤ n*(1/w^2))
    (hm : M ≤ δ*(√((a+b)/4))^3*(n/w^3))
    (ht : (n:ℝ)*(1/w^2) ≤ n*bandLevel p q s a b r ℓ-t)
    (ht' : (n:ℝ)*bandLevel p q s a b r ℓ-t ≤ 2*(n*(1/w^2)))
    (hf : (n:ℝ)*(1/w^2) ≤ n*bandLevel p q s a b r ℓ-f)
    (hf' : (n:ℝ)*bandLevel p q s a b r ℓ-f ≤ 2*(n*(1/w^2))) :
    phaseTop c s (arcDepth c s u v) (spinSlope p) (spinSlope q)
      (arcBand p q r u v a b R) M L (n-2*k.val)
      (spinEnergy p n k.val) (spinEnergy q n k.val) w
      (max (spinSlope p) (spinSlope q)) t f C (bandCap n p q c s w L t f C k) := by
  have hn' : (0:ℝ) < n := by positivity
  have hw' : 0 < w := by linarith
  have hk : 2*k.val ≤ n := by omega
  have hh : δ*n ≤ ((n-2*k.val:ℕ):ℝ) := by
    rw [Nat.cast_sub hk,Nat.cast_mul,Nat.cast_ofNat]
    linarith [(div_le_iff₀ hn').mp hr,mul_pos hδ hn']
  have hh' : 0 < n-2*k.val := by exact_mod_cast ((mul_pos hδ hn').trans_le hh)
  obtain ⟨h₁,h₂⟩ := arc_adjusted_tube k hp hp' hn hδ hl hr ho ht ht'
  obtain ⟨h₃,h₄⟩ := arc_adjusted_tube k hq hq' hn hδ hl hr ho hf hf'
  obtain ⟨hreg,h₅,h₆⟩ := arc_in_region hp hp' hq hq' hc hs huv h
    (by positivity : 0 < 1/w^2) (arc_width_near hw hz he) h₁ h₂ h₃ h₄
  rw [arc_adjusted _ _ hn hk,arc_adjusted _ _ hn hk] at hreg h₅ h₆
  obtain ⟨_,_,_,_,_,_,ha,hb,hrr,hrr',_⟩ := h
  have hK := (spin_slope_pos hp hp').trans_le (le_max_left (spinSlope p) (spinSlope q))
  obtain ⟨hd,hd',hd''⟩ := arc_width_bound hδ (by positivity : 0 < (a+b)/4)
    (arc_upper_pos hrr hrr' ha hb p u v) hK hn' hw' hh hz hm h₅ h₆
  refine ⟨hh',hreg,hd,hd',hd'',?_⟩
  unfold bandCap
  dsimp only
  rw [mul_div_cancel₀ _ (by positivity : (4:ℝ)*C ≠ 0)]

end QuantumCommon
