import QuantumCommon.StripBounds
import QuantumCommon.StripSourceContinuous
import QuantumCommon.DriftLocal

noncomputable section
namespace QuantumCommon
open Real

variable {p q c s u v ℓ a b r V ρ δ C L U : ℝ} {z : ℝ → ℝ → ℝ}

set_option maxHeartbeats 1400000 in
theorem strip_input
    (hp : 0 < p) (hp' : p < 1/2) (hq : 0 < q) (hq' : q < 1/2)
    (hc : 0 < c) (hs : 0 < s) (huv : c^2+s^2=1)
    (h : arcTie p q c s u v ℓ a b r) (hV : V=bandLevel p q s a b r ℓ)
    (hρ : 0 < ρ) (hδ : 0 < δ) (hC : 0 < C) (hU : 0 < U)
    (hz : driftLipschitz V ρ C z) (hr : z V V=r) :
    ∃ B W P : ℝ, 0 < B ∧ 1 ≤ W ∧ 1 ≤ P ∧
    ∀ w : ℝ, W ≤ w → driftFixed p q c s V r δ L U w z →
    ∀ n : ℕ, 0 < n → P < n/w^3 →
      stripInput p q c s r V (2*C) B w (fun t f => stripCost p q c s (z t f) t f) n := by
  let D := 2*C
  let A := 1+C/4
  obtain ⟨B,X,P,hB,hX,hP,hbound⟩ := strip_source_continuous
    (D:=D) (E:=U*(A^2+A^3)) hp hp' hq hq' hc hs huv h
  obtain ⟨_,Y,Q,_,_,_,hdom⟩ := strip_source_domain (D:=D) hp hp' hq hq' hc hs huv h
  let W := max (max X Y) (max (2/ρ) ((D+1)/δ))
  refine ⟨B,W,max P Q,hB,hX.trans ((le_max_left _ _).trans (le_max_left _ _)),
    hP.trans (le_max_left _ _),?_⟩
  intro w hw hshape n hn hsize
  unfold W at hw
  simp only [max_le_iff] at hw
  obtain ⟨⟨h₁,h₂⟩,h₃,h₄⟩ := hw
  obtain ⟨hsize₁,hsize₂⟩ := max_lt_iff.mp hsize
  have hw₁ := hX.trans h₁
  have hw₀ := zero_lt_one.trans_le hw₁
  have hn' : (0:ℝ) < n := by positivity
  have hρ' : 2/w^2 ≤ ρ := by
    apply (div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 2) hw₀
      (show w ≤ w^2 by nlinarith only [hw₁])).trans
    rw [div_le_iff₀ hw₀,mul_comm]
    exact (div_le_iff₀ hρ).mp h₃
  have hδ' : (D+1)/w ≤ δ := by
    rw [div_le_iff₀ hw₀,mul_comm]
    exact (div_le_iff₀ hδ).mp h₄
  have hlarge : w^3 ≤ (n:ℝ) := (one_le_div (by positivity)).mp (hP.trans hsize₁.le)
  obtain ⟨Z,hZ,hwindow⟩ := drift_window hn hw₁ hlarge hρ' hC.le hr hz
  refine ⟨Z,hZ,?_⟩
  intro t ht ht' k hk
  let f := n*V-(n:ℝ)/w^2
  let H := 1/4*min ((n:ℝ)/w^2) (√(n*w))
  have hH : H ≤ 1/4*((n:ℝ)/w^2) :=
    mul_le_mul_of_nonneg_left (min_le_left _ _) (by norm_num)
  have hH' : H ≤ (n:ℝ)/w^2 := hH.trans (mul_le_of_le_one_left (by positivity) (by norm_num))
  have ht₁ := strip_inner_zone (strip_inner (V:=V) hn' hH ht ht')
  have hf₁ := strip_inner_zone (strip_inner (V:=V) (w:=w) (t:=f) (H:=0) hn'
    (by positivity) (by unfold f;rw [sub_zero]) le_rfl)
  obtain ⟨_,_,hk',_⟩ := hdom k hn h₂ hsize₂ hZ hk
  have hc₀ := (hshape.shape hδ').cost ht₁ hf₁ hn'.le hU.le hk' (hwindow t ht ht' k hk).2
  rw [stripSignal,← mul_assoc]
  exact hbound k hn h₁ hsize₁ (congrArg (fun x : ℝ => n*x) hV) hH' hZ ht ht' hk hc₀

end QuantumCommon
