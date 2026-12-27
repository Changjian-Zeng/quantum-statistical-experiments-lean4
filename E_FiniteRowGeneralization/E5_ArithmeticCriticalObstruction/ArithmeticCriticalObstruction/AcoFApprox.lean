import AcoBase

namespace ArithmeticCriticalObstruction
open Matrix Finset QuantumCommon BlockDiagMemory QCert
open scoped MatrixOrder ComplexOrder Kronecker


open Filter Topology

theorem f_near_rat {t : ℝ} (ht : t ∈ Set.Icc (1/3:ℝ) (2/3)) :
    ∃ᶠ x in 𝓝 t, x ∈ Set.Icc (1/3:ℝ) (2/3) ∧ ¬ Irrational x := by
  apply Filter.frequently_iff_forall_eventually_exists_and.mpr
  intro P hP
  by_cases ha : Irrational t
  · have h1 : 1/3 < t :=
      ht.1.lt_of_ne (fun he => ha ⟨1/3,by push_cast; exact he⟩)
    have h2 : t < 2/3 :=
      ht.2.lt_of_ne (fun he => ha ⟨2/3,by push_cast; exact he.symm⟩)
    obtain ⟨ε,he,h⟩ := Metric.eventually_nhds_iff.mp
      (hP.and (show ∀ᶠ y in 𝓝 t, y ∈ Set.Ioo (1/3:ℝ) (2/3) from Ioo_mem_nhds h1 h2))
    obtain ⟨r,hr,hr'⟩ := exists_rat_btwn (show t < t+ε by linarith)
    obtain ⟨hp,hx,hy⟩ := h (y := (r:ℝ)) (by rw [Real.dist_eq,abs_of_pos (by linarith)]; linarith)
    exact ⟨r,⟨⟨hx.le,hy.le⟩,fun hi => hi ⟨r,rfl⟩⟩,hp⟩
  exact ⟨t,⟨ht,ha⟩,hP.self_of_nhds⟩

theorem f_near {u v : ℝ} (hu : 1 < u) (hv : 0 < v)
    (ht : Real.log v / Real.log u ∈ Set.Icc (1/3:ℝ) (2/3)) :
    ∃ᶠ w in 𝓝 v, 0 < w ∧ Real.log w / Real.log u ∈ Set.Icc (1/3:ℝ) (2/3) ∧
      ¬ Irrational (Real.log w / Real.log u) := by
  let t := Real.log v / Real.log u
  let f := fun x => Real.exp (x * Real.log u)
  have hn := (Real.log_pos hu).ne'
  have he : f t = v := by simp [f,t,hn,Real.exp_log hv]
  have hf : Continuous f := by unfold f; fun_prop
  have hg := hf.tendsto t
  rw [he] at hg
  apply hg.frequently
  refine (f_near_rat ht).mono fun x hx => ⟨Real.exp_pos _,?_⟩
  simp only [f,Real.log_exp,mul_div_cancel_right₀ _ hn]
  exact hx

end ArithmeticCriticalObstruction
