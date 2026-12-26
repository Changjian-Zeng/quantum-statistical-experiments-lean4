import LatticeReturn.Core

noncomputable section
namespace LatticeReturn.Far
open Real Filter Set Topology

variable {g f k l : ℝ → ℝ} {z : ℝ}

theorem far_decrease_left (hd : HasDerivAt g (k (1/2)) (1/2)) (hz : z < k (1/2)) :
    ∃ t : ℝ, 0 < t ∧ t < 1/2 ∧ g t - t*z < g (1/2) - (1/2)*z := by
  let F (t : ℝ) := g t - t*z
  have d : HasDerivAt F (k (1/2)-z) (1/2) := by
    have h := hd.sub ((hasDerivAt_id' (1/2:ℝ)).mul_const z)
    rw [one_mul] at h
    exact h
  have pos : ∀ᶠ u in 𝓝[<] (0:ℝ), 0 < u⁻¹ * (F (1/2+u)-F (1/2)) :=
    d.tendsto_slope_zero_left.eventually (lt_mem_nhds (sub_pos.mpr hz))
  have near : ∀ᶠ u in 𝓝[<] (0:ℝ), -(1/2:ℝ) < u :=
    (lt_mem_nhds (by norm_num : -(1/2:ℝ) < 0) : Ioi (-(1/2:ℝ)) ∈ 𝓝 (0:ℝ)).filter_mono
      nhdsWithin_le_nhds
  obtain ⟨u,hu,hh,hl⟩ := (eventually_mem_nhdsWithin.and (pos.and near)).exists
  change u < 0 at hu
  refine ⟨1/2+u,by linarith,by linarith,?_⟩
  change F (1/2+u) < F (1/2)
  by_contra! h
  exact hh.not_ge (mul_nonpos_of_nonpos_of_nonneg (inv_nonpos.mpr hu.le) (sub_nonneg.mpr h))

theorem far_decrease_right (hd : HasDerivAt f (l (1/2)) (1/2)) (hz : l (1/2) < z) :
    ∃ t : ℝ, 1/2 < t ∧ f t - (t-1/2)*z < f (1/2) := by
  let F (t : ℝ) := f t - t*z
  have d : HasDerivAt F (l (1/2)-z) (1/2) := by
    have h := hd.sub ((hasDerivAt_id' (1/2:ℝ)).mul_const z)
    rw [one_mul] at h
    exact h
  have neg : ∀ᶠ u in 𝓝[>] (0:ℝ), u⁻¹ * (F (1/2+u)-F (1/2)) < 0 :=
    d.tendsto_slope_zero_right.eventually (gt_mem_nhds (sub_neg.mpr hz))
  obtain ⟨u,hu,hh⟩ := (eventually_mem_nhdsWithin.and neg).exists
  change 0 < u at hu
  have he := sub_neg.mp (neg_of_mul_neg_right hh (by positivity))
  unfold F at he
  exact ⟨1/2+u,by linarith,by linarith⟩

theorem far_low_selection (hd : HasDerivAt g (k (1/2)) (1/2))
    (hl : Continuous l) (h0 : l 0 = 0) (he : g (1/2) = f (1/2))
    (gap : ∀ t : ℝ, 0 < t → t < 1/2 → g t < f t)
    (hz : 0 < z) (hzk : z < k (1/2)) :
    ∃ t : ℝ, 0 < t ∧ t ≤ 1/2 ∧ ∃ s : ℝ,
      g t - t*z < f s - s*l s - |l s-z|/2 := by
  rcases lt_or_ge z (l (1/2)) with lt|le
  · obtain ⟨s,hs,hs'⟩ := intermediate_value_Icc (show (0:ℝ) ≤ 1/2 by norm_num)
      hl.continuousOn (show z ∈ Icc (l 0) (l (1/2)) by rw [h0]; exact ⟨hz.le,lt.le⟩)
    have hp := hs.1.lt_of_ne fun h => by rw [← h,h0] at hs'; exact hz.ne hs'
    have hr := hs.2.lt_of_ne fun h => by rw [h] at hs'; exact lt.ne hs'.symm
    refine ⟨s,hp,hr.le,s,?_⟩
    rw [hs',sub_self,abs_zero,zero_div,sub_zero]
    exact sub_lt_sub_right (gap s hp hr) _
  obtain ⟨t,ht,ht',lt⟩ := far_decrease_left hd hzk
  refine ⟨t,ht,ht'.le,1/2,?_⟩
  rw [abs_of_nonpos (sub_nonpos.mpr le)]
  linarith

theorem far_high_selection (hd : HasDerivAt f (l (1/2)) (1/2))
    (hg : Continuous g) (hk : Continuous k) (inc : StrictMono k)
    (top : ∃ a, 1 < k a) (he : g (1/2) = f (1/2))
    (gap : ∀ s : ℝ, 1/2 < s → f s < g s)
    (hz : l (1/2) < z) (hz1 : z ≤ 1) :
    ∃ t : ℝ, 1/2 < t ∧ ∃ s : ℝ, z < k s ∧
      f t - (t-1/2)*z < g s - (s-1/2)*k s := by
  suffices ∃ t : ℝ, 1/2 < t ∧ ∃ s : ℝ, z ≤ k s ∧
      f t - (t-1/2)*z < g s - (s-1/2)*k s by
    obtain ⟨t,ht,s,hs,lt⟩ := this
    let G (v : ℝ) := g v - (v-1/2)*k v
    have cont : Continuous G := by unfold G; fun_prop
    have near : ∀ᶠ u in 𝓝[>] s, f t - (t-1/2)*z < G u :=
      (cont.continuousAt.eventually (lt_mem_nhds lt)).filter_mono nhdsWithin_le_nhds
    obtain ⟨u,hu,hu'⟩ := (eventually_mem_nhdsWithin.and near).exists
    exact ⟨t,ht,u,hs.trans_lt (inc hu),hu'⟩
  rcases le_or_gt z (k (1/2)) with le|lt
  · obtain ⟨t,ht,lt⟩ := far_decrease_right hd hz
    exact ⟨t,ht,1/2,le,by rw [sub_self,zero_mul,sub_zero,he]; exact lt⟩
  obtain ⟨a,ha⟩ := top
  have ha' := hz1.trans_lt ha
  obtain ⟨s,_,hs⟩ := intermediate_value_Icc (inc.lt_iff_lt.mp (lt.trans ha')).le
    hk.continuousOn (show z ∈ Icc (k (1/2)) (k a) from ⟨lt.le,ha'.le⟩)
  have h : 1/2 < s := inc.lt_iff_lt.mp (lt.trans_eq hs.symm)
  exact ⟨s,h,s,hs.ge,by rw [hs]; exact sub_lt_sub_right (gap s h) _⟩

end LatticeReturn.Far
