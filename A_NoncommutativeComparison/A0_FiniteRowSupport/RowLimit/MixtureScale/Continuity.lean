import MixtureScale.Base

namespace MixtureScale

theorem almost_edge {S : Set ℝ} (hs : S.Nonempty) (f : ℝ → ℝ)
    (hf : ∀ y ∈ S, 0 ≤ f y) {ε : ℝ} (he : 0 < ε) :
    ∃ y ∈ S, ∀ z ∈ S, f y < f z + ε := by
  have hb : BddBelow (f '' S) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨y,hy,rfl⟩
    exact hf y hy
  obtain ⟨_,⟨y,hy,rfl⟩,hy'⟩ := exists_lt_of_csInf_lt (hs.image f)
    (lt_add_of_pos_right (sInf (f '' S)) he)
  exact ⟨y,hy,fun z hz => hy'.trans_le (add_le_add_left (csInf_le hb ⟨z,hz,rfl⟩) ε)⟩

theorem right_edge {h : ℝ → ℝ} (inc : StrictMonoOn h I) (mid : MidOrder h)
    {x : ℝ} (hx : x ∈ I) {ε : ℝ} (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ y ∈ I, y-x < δ → h y - h x < ε := by
  by_cases top : x < 1
  · let S := Set.Ioc x 1
    have hs : S.Nonempty := ⟨1,top,le_rfl⟩
    have incl : S ⊆ I := fun _ hy => ⟨hx.1.trans hy.1.le, hy.2⟩
    have split (y : ℝ) (hy : y ∈ S) : (x+y)/2 ∈ S ∧ (x+y)/2 < y := by
      obtain ⟨a,b⟩ := hy
      exact ⟨⟨by linarith,by linarith⟩,by linarith⟩
    have near := fun {r : ℝ} (hr : 0 < r) =>
      almost_edge hs (fun y => h y - h x)
        (fun _ hy => (sub_pos.mpr (inc hx (incl hy) hy.1)).le) hr
    obtain ⟨y,hy,ay⟩ := near he
    let z := (x+y)/2
    have hz : z ∈ S := (split y hy).1
    have zy : z < y := (split y hy).2
    have w : (z+y)/2 ∈ S := ⟨by linarith [hz.1],by linarith [hy.2]⟩
    have pos := sub_pos.mpr (inc (incl w) (incl hy) (show (z+y)/2 < y by linarith))
    obtain ⟨b,hb,ab⟩ := near pos
    have small : h b - h x < h y - h z := by
      by_contra! g
      have e := (mid z (incl hz) y (incl hy) x hx b (incl hb) g).2
      linarith [ab _ (split b hb).1]
    refine ⟨b-x,sub_pos.mpr hb.1,fun a ha hax => ?_⟩
    linarith [ay z hz, inc ha (incl hb) (show a < b by linarith)]
  refine ⟨1,zero_lt_one,fun a ha _ => ?_⟩
  linarith [inc.monotoneOn ha hx (ha.2.trans (le_of_not_gt top))]

theorem left_edge {h : ℝ → ℝ} (inc : StrictMonoOn h I) (mid : MidOrder h)
    {x : ℝ} (hx : x ∈ I) {ε : ℝ} (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ y ∈ I, x-y < δ → h x - h y < ε := by
  by_cases bot : 0 < x
  · let S := Set.Ico 0 x
    have hs : S.Nonempty := ⟨0,le_rfl,bot⟩
    have incl : S ⊆ I := fun _ hy => ⟨hy.1, hy.2.le.trans hx.2⟩
    have split (y : ℝ) (hy : y ∈ S) : (y+x)/2 ∈ S ∧ y < (y+x)/2 := by
      obtain ⟨a,b⟩ := hy
      exact ⟨⟨by linarith,by linarith⟩,by linarith⟩
    have near := fun {r : ℝ} (hr : 0 < r) =>
      almost_edge hs (fun y => h x - h y)
        (fun _ hy => (sub_pos.mpr (inc (incl hy) hx hy.2)).le) hr
    obtain ⟨y,hy,ay⟩ := near he
    let z := (y+x)/2
    have hz : z ∈ S := (split y hy).1
    have yz : y < z := (split y hy).2
    have w : (y+z)/2 ∈ S := ⟨by linarith [hy.1],by linarith [hz.2]⟩
    have pos := sub_pos.mpr (inc (incl hy) (incl w) (show y < (y+z)/2 by linarith))
    obtain ⟨b,hb,ab⟩ := near pos
    have small : h x - h b < h z - h y := by
      by_contra! g
      have e := (mid y (incl hy) z (incl hz) b (incl hb) x hx g).1
      linarith [ab _ (split b hb).1]
    refine ⟨x-b,sub_pos.mpr hb.2,fun a ha hxa => ?_⟩
    linarith [ay z hz, inc (incl hb) ha (show b < a by linarith)]
  refine ⟨1,zero_lt_one,fun a ha _ => ?_⟩
  linarith [inc.monotoneOn hx ha ((le_of_not_gt bot).trans ha.1)]

theorem continuous {h : ℝ → ℝ} (inc : StrictMonoOn h I) (mid : MidOrder h) : ContinuousOn h I := by
  intro x hx
  apply Metric.continuousWithinAt_iff.mpr
  intro ε he
  obtain ⟨a,ha,hl⟩ := left_edge inc mid hx he
  obtain ⟨b,hb,hr⟩ := right_edge inc mid hx he
  refine ⟨min a b,lt_min ha hb,fun y hy e => ?_⟩
  rw [Real.dist_eq,lt_min_iff] at e
  rw [Real.dist_eq,abs_lt]
  have ep := abs_lt.mp e.1
  have eq := abs_lt.mp e.2
  exact ⟨by linarith [hl y hy (by linarith)],hr y hy eq.2⟩

end MixtureScale
