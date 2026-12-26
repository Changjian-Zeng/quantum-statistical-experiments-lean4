import RankedRecovery
import RepeatedGerm
noncomputable section
namespace SpectralPairs
open Matrix Filter Topology
open scoped MatrixOrder ComplexOrder

variable {m n : ℕ} {A B : Mat m} {X : Mat n} {b : Fin n → ℝ}

theorem small_chart (p : Support A B X b) (hn : n ≤ 3) :
    ∃ (Z : Mat n) (w : Fin n → ℝ) (s : Support A B Z w),
      divergence s = divergence p ∧ MomentChart s Bool := by
  by_cases hb : n = 3 → Function.Injective b
  · obtain ⟨Z,w,s,e,g,_⟩ := sorted_chart p hn hb
    exact ⟨Z,w,s,e,g⟩
  push Not at hb
  obtain ⟨rfl,rep⟩ := hb
  obtain ⟨Z,w,s,e,_,g⟩ := rebase_repeated_germ p rep
  exact ⟨Z,w,s,e,chart_small s g⟩

theorem stable_chart {I : Type} [Fintype I] (p : Support A B X b)
    (hp : MomentChart p I) (c y : Fin n → ℝ) (hy : ∀ i, 0 < y i)
    (he : ∀ u > 0, curve p u = moment c y u) :
    StableMass p := by
  obtain ⟨q,hq,F,hf,vf⟩ := hp
  let G := fun z : Option I → ℝ => F z - moment c y (z none)
  have pr : AnalyticAt ℝ (fun z : Option I → ℝ => z none) 0 :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Option I => ℝ) none).analyticAt _
  have hg : AnalyticAt ℝ G 0 :=
    hf.sub ((analytic_moment c y _ (Set.mem_univ _)).comp pr)
  have h : ∀ᶠ j : ℕ in atTop, G (argument q j (j:ℝ)⁻¹) = 0 := by
    filter_upwards [vf,eventually_gt_atTop 0] with j e pos
    unfold G
    rw [e,← curve_at p pos,he _ (by positivity)]
    exact sub_self _
  obtain ⟨ρ,hr,z⟩ := germ_separate hq hg h
  have eq : ∀ᶠ j in atTop, mass b (atoms p j) = mass c y := by
    filter_upwards [vf,z] with j e hj
    apply mass_of_interval (atoms_pos p j) hy hr
    intro u hu
    rw [← e]
    exact sub_eq_zero.mp (hj u ((abs_of_pos hu.1).le.trans hu.2.le))
  obtain ⟨j,hj⟩ := eq.exists
  exact ⟨atoms p j,atoms_pos p j,eq.mono fun _ hi => hi.trans hj.symm⟩

end SpectralPairs
