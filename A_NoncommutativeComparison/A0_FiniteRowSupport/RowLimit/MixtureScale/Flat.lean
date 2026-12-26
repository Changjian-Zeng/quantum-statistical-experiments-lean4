import MixtureScale.Base

namespace MixtureScale

variable {h : ℝ → ℝ}

theorem flat_segment (mono : MonotoneOn h I) (flat : Flat h)
    {a b : ℝ} (ha : a ∈ I) (hb : b ∈ I) (ab : a < b) (eq : h a = h b)
    {p q : ℝ} (hp : p ∈ J) (hq : q ∈ J) (le : p ≤ q) : h p = h q := by
  have hp' : p ∈ I := ⟨hp.1.le,hp.2.le⟩
  have hq' : q ∈ I := ⟨hq.1.le,hq.2.le⟩
  refine (mono hp' hq' le).eq_or_lt.resolve_right ?_
  intro gap
  let d := min p (1-q)
  have dp : d ≤ p := min_le_left _ _
  have dq : d ≤ 1-q := min_le_right _ _
  have hd : 0 < d := lt_min hp.1 (sub_pos.mpr hq.2)
  have dl : d < 1 := dp.trans_lt hp.2
  have di : d ∈ I := ⟨hd.le,dl.le⟩
  have den := sub_pos.mpr dl
  let s := d*(b-a)
  have hs : 0 < s := mul_pos hd (sub_pos.mpr ab)
  have sd : s ≤ d := mul_le_of_le_one_right hd.le (by linarith only [ha.1,hb.2])
  have step (u : ℝ) (pu : p ≤ u) (uq : u < q) : h u = h (u+s) := by
    let x := (u-d*a)/(1-d)
    have hx : x ∈ I := by
      refine ⟨div_nonneg (sub_nonneg.mpr ?_) den.le,(div_le_one den).mpr ?_⟩
      · exact (mul_le_of_le_one_right hd.le ha.2).trans (dp.trans pu)
      linarith only [mul_nonneg hd.le ha.1,uq,dq]
    have e := flat d di x hx a ha b hb eq
    have split : (1-d)*x = u-d*a := mul_div_cancel₀ _ den.ne'
    rw [split,sub_add_cancel,show u-d*a+d*b = u+s by unfold s; ring] at e
    exact e
  have all (n : ℕ) : p+(n:ℝ)*s < q ∧ h (p+(n:ℝ)*s) = h p := by
    induction n with
    | zero =>
      have lt : p < q := le.lt_of_ne (fun e => gap.ne (congrArg h e))
      simpa using lt
    | succ n ih =>
      let u := p+(n:ℝ)*s
      have pu : p ≤ u := le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg n) hs.le)
      have e : h (u+s) = h p := (step u pu ih.1).symm.trans ih.2
      rw [Nat.cast_succ,add_mul,one_mul,← add_assoc]
      refine ⟨?_,e⟩
      by_contra! bad
      have us : u+s ∈ I := ⟨by linarith only [hp.1,pu,hs],
        by linarith only [show u < q from ih.1,sd,dq]⟩
      exact gap.not_ge ((mono hq' us bad).trans_eq e)
  obtain ⟨n,hn⟩ := exists_nat_gt ((q-p)/s)
  linarith only [(div_lt_iff₀ hs).mp hn,(all n).1]

theorem flat_cases (mono : MonotoneOn h I) (flat : Flat h) (mid : MidOrder h) :
    StrictMonoOn h I ∨ (∀ p ∈ J, h p = h 0) ∨ (∀ p ∈ J, h p = h 1) := by
  by_cases strict : StrictMonoOn h I
  · exact Or.inl strict
  right
  unfold StrictMonoOn at strict
  push Not at strict
  obtain ⟨a,ha,b,hb,ab,ba⟩ := strict
  have eq := (mono ha hb ab.le).antisymm ba
  have m : (1:ℝ)/2 ∈ J := by norm_num [J]
  have const (p : ℝ) (hp : p ∈ J) : h p = h (1/2) := by
    rcases le_total p (1/2) with le|le
    · exact flat_segment mono flat ha hb ab eq hp m le
    exact (flat_segment mono flat ha hb ab eq m hp le).symm
  have l := const ((0+1/2)/2) (by norm_num [J])
  have r := const ((1/2+1)/2) (by norm_num [J])
  have lo : (0:ℝ) ∈ I := by norm_num [I]
  have hi : (1:ℝ) ∈ I := by norm_num [I]
  have mm : (1:ℝ)/2 ∈ I := ⟨m.1.le,m.2.le⟩
  rcases le_total (h (1/2) - h 0) (h 1 - h (1/2)) with le|le
  · have e := (mid 0 lo _ mm _ mm 1 hi le).1
    exact Or.inl fun p hp => (const p hp).trans
      (le_antisymm (by linarith only [l,r,e]) (mono lo mm m.1.le))
  have e := (mid _ mm 1 hi 0 lo _ mm le).2
  exact Or.inr fun p hp => (const p hp).trans
    (le_antisymm (mono mm hi m.2.le) (by linarith only [l,r,e]))

end MixtureScale
