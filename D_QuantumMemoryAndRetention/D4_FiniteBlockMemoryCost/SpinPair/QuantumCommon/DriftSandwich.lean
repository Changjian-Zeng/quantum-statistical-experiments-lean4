import QuantumCommon.DriftTransform

noncomputable section
namespace QuantumCommon
open Real

def driftSandwich (G : ℝ → ℝ → ℝ → ℝ) (V r R l u : ℝ) : Prop :=
  ∀ d z t f, 0 ≤ d → d + |z-r| < R →
    d/4 ≤ V-t → V-t ≤ 4*d → d/4 ≤ V-f → V-f ≤ 4*d →
    l*(d+(z-r)^2) ≤ G t f z ∧ G t f z ≤ u*(d+(z-r)^2)

variable {p q c s u v a b ℓ V r R : ℝ} {G : ℝ → ℝ → ℝ → ℝ}

set_option maxHeartbeats 1200000 in
theorem driftExtension.sandwich (hp : 0 < p) (hp' : p < 1/2)
    (hq : 0 < q) (hq' : q < 1/2) (hc : 0 < c) (hs : 0 < s) (huv : c^2+s^2=1)
    (h : arcTie p q c s u v ℓ a b r) (hV : V = bandLevel p q s a b r ℓ)
    (hR : 0 < R) (hG : driftExtension p q c s V r R G) :
    ∃ δ l U : ℝ, 0 < δ ∧ δ ≤ R ∧ 0 < l ∧ 0 < U ∧ driftSandwich G V r δ l U := by
  subst V
  have h₀ := h
  obtain ⟨hu,_,_,_,hy,_,ha,hb,hr,hr',_⟩ := h₀
  have hε := (arc_quadratic hp hp' hq hq' hc hs huv h).1
  have hη := arc_depth_pos hc hu hy
  have hB := arc_upper_pos hr hr' ha hb p u v
  obtain ⟨l,U,hl,hU,hbounds⟩ := phase_rate_uniform hc hs huv
    (show 0 < 2*arcDepth c s u v by positivity)
  have hpos : 0 < 1/2-r := by linarith
  refine ⟨min R (arcRange p q c s u v r/2),min 1 ((1/2-r)*l)*((a+b)/4),
    max 1 U*arcUpper p r u v a b,by positivity,min_le_left _ _,by positivity,
    by positivity,?_⟩
  intro d z t f hd hbox ht ht' hf hf'
  obtain ⟨hb₁,hb₂⟩ := lt_min_iff.mp hbox
  have hw : 2*(d+|z-r|) < arcRange p q c s u v r := by linarith only [hb₂]
  obtain ⟨hreg,h₁,h₂⟩ := drift_including_contact hp hp' hq hq' hc hs huv h hd hw ht ht' hf hf'
  obtain ⟨hX,he⟩ := hG _ _ _ _ hd hb₁ ht ht' hf hf'
  obtain ⟨h₃,h₄⟩ := hbounds _ _ hreg
  have hw' := hw
  unfold arcRange at hw'
  simp only [lt_min_iff] at hw'
  have hz : 1/2-r ≤ 1-2*z := by linarith [le_abs_self (z-r)]
  have hz' : 1-2*z ≤ 1 := by linarith [neg_le_abs (z-r)]
  have hY := (show 0 ≤ (a+b)/4*(d+(z-r)^2) by positivity).trans h₁
  have hr₀ := (show 0 ≤ l*(√(phaseDeficit c s (arcCut p z t) (arcCut q z f)))^3
    by positivity).trans h₃
  unfold stripCost at he
  have he₁ := (mul_le_mul hz h₃ (by positivity) (hpos.le.trans hz)).trans_eq he
  rw [← mul_assoc] at he₁
  have he₂ := he.symm.trans_le ((mul_le_of_le_one_left hr₀ hz').trans h₄)
  obtain ⟨hx,hy⟩ := drift_transform_bounds hX hY he₁ he₂
  rw [mul_assoc, mul_assoc (max 1 U)]
  exact ⟨(mul_le_mul_of_nonneg_left h₁ (by positivity)).trans hx,
    hy.trans (mul_le_mul_of_nonneg_left h₂ (by positivity))⟩

end QuantumCommon
