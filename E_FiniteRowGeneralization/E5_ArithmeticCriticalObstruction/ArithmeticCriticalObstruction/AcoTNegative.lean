import AcoTRatio

namespace ArithmeticCriticalObstruction
open Set Filter Topology

theorem rational_near {x : ℝ} {P : ℝ → Prop} (h : ∀ᶠ y in 𝓝 x, P y) :
    ∃ a : ℚ, P a := by
  obtain ⟨l,u,⟨hl,hu⟩,h'⟩ := mem_nhds_iff_exists_Ioo_subset.mp h
  obtain ⟨a,ha,ha'⟩ := exists_rat_btwn (hl.trans hu)
  exact ⟨a,h' ⟨ha,ha'⟩⟩

theorem rejected_fiber (a : ℚ) {s : Set ℝ} (hs : IsOpen s) {v : ℝ}
    (hv : v ∈ s) (ho : ((a:ℝ),v) ∈ Omega) :
    ∃ b : ℚ, (b:ℝ) ∈ s ∧ ((a:ℝ),(b:ℝ)) ∈ Omega ∧ ¬ Accept ((a:ℝ),(b:ℝ)) := by
  have hp : ∀ᶠ y in 𝓝 v, y ∈ s ∧ ((a:ℝ),y) ∈ Omega :=
    (hs.eventually_mem hv).and ((continuous_const.prodMk continuous_id).continuousAt.eventually_mem
      (omega_open.mem_nhds ho))
  obtain ⟨l,u,⟨hl,hu⟩,h⟩ := mem_nhds_iff_exists_Ioo_subset.mp hp
  obtain ⟨b,hb,hb'⟩ := exists_rat_btwn (hl.trans hu)
  have hd : 0 < (a.den:ℝ) := by exact_mod_cast a.den_pos
  have hv' : 0 < 1 / (a.den:ℝ) := by positivity
  obtain ⟨c,hc,hc'⟩ := exists_rat_btwn (lt_min hb' (lt_add_of_pos_right (b:ℝ) hv'))
  have hm := h (show (b:ℝ) ∈ Ioo l u from ⟨hb,hb'⟩)
  have hn := h (show (c:ℝ) ∈ Ioo l u from ⟨hb.trans hc,(lt_min_iff.mp hc').1⟩)
  by_cases hy : Accept ((a:ℝ),(b:ℝ))
  · refine ⟨c,hn.1,hn.2,?_⟩
    intro hz
    obtain ⟨r,hr⟩ := accepted_integer hm.2 hy
    obtain ⟨k,hk⟩ := accepted_integer hn.2 hz
    have h₁ : (r:ℝ) < k := by rw [←hr,←hk]; exact mul_lt_mul_of_pos_right hc hd
    have h₂ : (k:ℝ) < r + (1:ℝ) := by
      rw [← hr,← hk]
      have hw : (c:ℝ) - b < 1 / a.den := by linarith [(lt_min_iff.mp hc').2]
      linarith [(lt_div_iff₀ hd).mp hw]
    have h₃ : r < k := by exact_mod_cast h₁
    have h₄ : k < r+1 := by exact_mod_cast h₂
    omega
  exact ⟨b,hm.1,hm.2,hy⟩

theorem rejected_open {U : Set (ℝ × ℝ)} (hU : IsOpen U) {x : ℝ × ℝ}
    (hx : x ∈ U) (ho : x ∈ Omega) :
    ∃ z ∈ U, z ∈ RatRegion ∧ ¬ Accept z := by
  obtain ⟨u,v⟩ := x
  have hc : Continuous (fun a : ℝ => (a,v)) := continuous_id.prodMk continuous_const
  obtain ⟨a,ha,ha'⟩ := rational_near (x := u)
    (P := fun a => (a,v) ∈ U ∧ (a,v) ∈ Omega)
    (hc.continuousAt.eventually_mem ((hU.inter omega_open).mem_nhds ⟨hx,ho⟩))
  have hc' : Continuous (fun b : ℝ => ((a:ℝ),b)) := continuous_const.prodMk continuous_id
  obtain ⟨b,hb,hb',hn⟩ := rejected_fiber a (hU.preimage hc') (v := v) ha ha'
  exact ⟨_,hb,⟨hb',⟨a,rfl⟩,⟨b,rfl⟩⟩,hn⟩

end ArithmeticCriticalObstruction

