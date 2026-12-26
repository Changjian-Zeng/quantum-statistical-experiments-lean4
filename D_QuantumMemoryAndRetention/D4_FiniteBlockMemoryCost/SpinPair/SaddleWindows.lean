import SaddleTurning

noncomputable section
namespace SaddleResponse
open Real Filter Topology AngleContact Set
open ArcDifferential (Parameters forward)
set_option maxHeartbeats 2100000

def Region {I : Type} (c s H k ε d gap i j w : ℝ) (u v : I → ℝ) : Prop :=
  (∃ δ θ E K T, ∃ p : ArcDifferential.Node, ArcDifferential.Certified δ θ E K T ∧
    p.c = c ∧ p.s = s ∧ H = p.H ∧ ArcDifferential.Scale δ E ε gap d p ∧
    ArcDifferential.Corners δ K T p k u v (i-1) (j-1) d w) ∨
  (∃ δ θ E K T r, ∃ p : Data, Certified δ θ E K T ∧
    p.c = c ∧ p.s = s ∧ H = p.H ∧ Scale δ E ε gap d p r ∧
    Corners δ K T p r k u v (i-1) (j-1) d w)

def Coverage (K T : Set Parameters) (ν η : ℝ) : Prop :=
  ∀ {I : Type} [Nonempty I] {u v : I → ℝ} {c s H k ε d gap i j w r L y S : ℝ},
    Size η L d ε → L^3 = H → y ∈ Icc (0:ℝ) 1 → i = H*X r → j = H*y →
    0 ≤ S → ν*S ≤ Y c s r-y+η/L^2 → Y c s r-y < η → gap ≤ η*d*√(1/L^2+S) →
    |k-H|+1 < η*L → (∀ z, |u z|+2 < η*L) → (∀ z, |v z|+2 < η*L) →
    Triples K T c s r H k d w u v → Region c s H k ε d gap i j w u v

theorem coverage {K T : Set Parameters} (hk : IsCompact K) (ht : IsCompact T)
    (ok : ∀ v ∈ K, Interior v.1.1 v.1.2.1 v.1.2.2.1)
    (ot : ∀ v ∈ T, Interior v.1.1 v.1.2.1 v.1.2.2.1)
    (sign : ∀ v ∈ K, forward v) {ν : ℝ} (nu : 0 < ν) :
    ∃ η > 0, Coverage K T ν η := by
  have ha : 0 < π/4 := by positivity
  have hb : π/4 < π/2 := by linarith [pi_pos]
  obtain ⟨U,hu,band⟩ := bounded hk ok
  have up := zero_lt_one.trans_le hu
  obtain ⟨δ,hδ,E,he,cs⟩ := certified ha le_rfl hk ht ok ot sign
  let A := max U (1/δ+1)
  have ua : U ≤ A := le_max_left _ _
  have pa := up.trans_le ua
  have join : 1 < δ*A^3 := by
    rw [mul_comm,← div_lt_iff₀ hδ]
    exact (lt_add_one (1/δ)).trans_le ((le_max_right _ _).trans
      (le_self_pow₀ (hu.trans ua) (by decide)))
  obtain ⟨ρ,hr,g⟩ := ArcDifferential.certified
  let M := U*A^2
  obtain ⟨σ,hσ,F,hf,ct⟩ := g M (by unfold M; positivity) ha hb
    (extend_compact hk ρ M) (extend_compact ht ρ M) (extend_interior ok ρ M)
    (extend_interior ot ρ M) (extend_forward sign ρ M)
  obtain ⟨η,h⟩ := small_exists up hr (lt_min hδ hσ) A ν (max E F)
  have b := h.mono up (lt_min hδ hσ) (min_le_left _ _) (le_max_left _ _)
  have a := h.mono up (lt_min hδ hσ) (min_le_right _ _) (le_max_right _ _)
  refine ⟨η,h.positive,?_⟩
  intro I ne u v c s H k ε d gap i j w r L y S sz cube hy hi hj hs low close cost height row col shifts
  have j₀ : Band U c s r := band _ (shifts.1 (Classical.arbitrary I)).1
  have l := sz.positive
  by_cases e : Y c s r-y ≤ A^2*(1/L)^2
  · have off := a.offset hu nu j₀ l cube hs low e
    exact Or.inl ⟨_,_,_,_,_,_,ct,rfl,rfl,rfl,a.turn hu nu j₀ hf sz cube hy low e cost,
      a.corners j₀ sz hi hj height row col shifts off⟩
  have far := not_le.mp e
  have z := lt_of_le_of_lt (by positivity) far
  have src : Coordinates c s r H y :=
    ⟨j₀.inside,by rw [← cube]; positivity,hy,sub_pos.mp z⟩
  have r₀ : A ≤ L*√(Y c s r-y) := by
    rw [mul_comm,← div_le_iff₀ l,Real.le_sqrt (by positivity) z.le,div_pow]
    simpa only [div_pow,one_pow,mul_one_div] using far.le
  have small : Y c s r-y ≤ reach c s r := close.le.trans (b.lower.trans j₀.reach)
  have g₁ : Y c s r-y ≤ A^2*(√(Y c s r-y))^2 := by
    rw [sq_sqrt z.le]
    exact le_mul_of_one_le_left z.le (one_le_pow₀ (hu.trans ua))
  have g₂ : 1/L^2 ≤ (√(Y c s r-y))^2 := by
    rw [sq_sqrt z.le]
    apply le_trans _ far.le
    rw [div_pow,one_pow]
    exact le_mul_of_one_le_left (by positivity) (one_le_pow₀ (hu.trans ua))
  have rate := b.rate nu (zero_lt_one.trans_le sz.loss) (sqrt_nonneg _) low g₁ g₂ cost
  obtain ⟨scale,t,_⟩ := src.threshold hδ he cube (b.threshold hu ua he join sz) j₀.lower
    small (close.trans (b.time hu)) r₀ rate
  have sl := mul_lt_mul_of_pos_right (b.time hu) l
  exact Or.inr ⟨_,_,_,_,_,_,_,cs,rfl,rfl,rfl,scale,src.corners l t hi hj (sz.high.trans sl)
    (height.trans sl) (fun z => (row z).trans sl) (fun z => (col z).trans sl) shifts⟩

end SaddleResponse

