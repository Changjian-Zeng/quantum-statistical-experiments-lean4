import AcoTDensity

namespace ArithmeticCriticalObstruction
open Set Filter Topology

theorem no_pointwise_extension (f : ℕ → Omega → ℝ) (hc : ∀ n, Continuous (f n))
    (g : Omega → ℝ) (hh : ∀ x, Tendsto (fun n => f n x) atTop (𝓝 (g x)))
    (h₁ : ∀ x : Omega, RatPoint x.val → Accept x.val → g x = 1)
    (h₀ : ∀ x : Omega, RatPoint x.val → ¬Accept x.val → g x = 0) : False := by
  let _ : BaireSpace Omega := omega_open.baireSpace
  let _ : Nonempty Omega := ⟨⟨_,omega_exists⟩⟩
  let H (m : ℕ) : Set Omega := ⋃ n ≥ m, {x | 2/3 < f n x}
  let L (m : ℕ) : Set Omega := ⋃ n ≥ m, {x | f n x < 1/3}
  have ho (m : ℕ) : IsOpen (H m) :=
    isOpen_iUnion fun n => isOpen_iUnion fun _ => isOpen_lt continuous_const (hc n)
  have lo (m : ℕ) : IsOpen (L m) :=
    isOpen_iUnion fun n => isOpen_iUnion fun _ => isOpen_lt (hc n) continuous_const
  have hd (m : ℕ) : Dense (H m) := by
    refine Dense.mono ?_ yes_density.2
    intro x hx
    have h := (hh x).eventually (lt_mem_nhds
      (show (2:ℝ)/3 < g x by rw [h₁ x hx.1 hx.2]; norm_num))
    obtain ⟨n,hn,hf⟩ := ((eventually_ge_atTop m).and h).exists
    exact mem_iUnion.mpr ⟨n,mem_iUnion.mpr ⟨hn,hf⟩⟩
  have ld (m : ℕ) : Dense (L m) := by
    refine Dense.mono ?_ no_density.2
    intro x hx
    have h := (hh x).eventually (gt_mem_nhds
      (show g x < (1:ℝ)/3 by rw [h₀ x hx.1 hx.2]; norm_num))
    obtain ⟨n,hn,hf⟩ := ((eventually_ge_atTop m).and h).exists
    exact mem_iUnion.mpr ⟨n,mem_iUnion.mpr ⟨hn,hf⟩⟩
  obtain ⟨x,hx⟩ := (dense_iInter_of_isOpen (f := fun m => H m ∩ L m)
    (fun m => (ho m).inter (lo m)) (fun m => (hd m).inter_of_isOpen_right (ld m) (lo m))).nonempty
  by_cases e : g x < 2/3
  · obtain ⟨m,hm⟩ := eventually_atTop.1 ((hh x).eventually (gt_mem_nhds e))
    obtain ⟨n,hn⟩ := mem_iUnion.mp (mem_iInter.mp hx m).1
    obtain ⟨hn,hf⟩ := mem_iUnion.mp hn
    exact (not_lt.mpr (hm n hn).le) hf
  have e' : 1/3 < g x := by linarith
  obtain ⟨m,hm⟩ := eventually_atTop.1 ((hh x).eventually (lt_mem_nhds e'))
  obtain ⟨n,hn⟩ := mem_iUnion.mp (mem_iInter.mp hx m).2
  obtain ⟨hn,hf⟩ := mem_iUnion.mp hn
  exact (not_lt.mpr (hm n hn).le) hf

end ArithmeticCriticalObstruction

