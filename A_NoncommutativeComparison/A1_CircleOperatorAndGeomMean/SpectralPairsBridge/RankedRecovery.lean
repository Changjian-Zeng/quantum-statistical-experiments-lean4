import LocalRecovery
import CubicGerm
noncomputable section
namespace SpectralPairs
open Matrix Filter Topology
open scoped MatrixOrder ComplexOrder

variable {m d n k : ℕ} {A B : Mat m} {C D : Mat d} {X : Mat n} {Y : Mat k}
    {b : Fin n → ℝ} {c : Fin k → ℝ}

theorem stable_diagonal {I : Type} [Fintype I] {x : Fin n → ℝ}
    (p : Support A B (diagReal (b*x)) b) (hx : ∀ i, 0 < x i) (hp : MomentChart p I) :
    StableMass p := by
  obtain ⟨q,hq,F,hf,vf⟩ := hp
  let G := fun z : Option I → ℝ => F z - moment b x (z none)
  have pr : AnalyticAt ℝ (fun z : Option I → ℝ => z none) 0 :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Option I => ℝ) none).analyticAt _
  have hg : AnalyticAt ℝ G 0 :=
    hf.sub ((analytic_moment b x _ (Set.mem_univ _)).comp pr)
  have h : ∀ᶠ j : ℕ in atTop, G (argument q j (j:ℝ)⁻¹) = 0 := by
    filter_upwards [vf,eventually_gt_atTop 0] with j e pos
    unfold G
    rw [e,← curve_at p pos,diagonal_curve p hx (by positivity)]
    exact sub_self _
  obtain ⟨ρ,hr,z⟩ := germ_separate hq hg h
  refine ⟨x,hx,?_⟩
  filter_upwards [vf,z] with j e hj
  apply mass_of_interval (atoms_pos p j) hx hr
  intro u hu
  rw [← e]
  exact sub_eq_zero.mp (hj u ((abs_of_pos hu.1).le.trans hu.2.le))

theorem chart_small (p : Support A B X b) (h : MomentGerm p) : MomentChart p Bool := by
  obtain ⟨q,hq,F,hf,vf⟩ := unit_chart p h
  let s := fun _ : Unit => false
  refine ⟨fun _ => q (),fun _ => hq (),_,analytic_lift s hf,?_⟩
  filter_upwards [vf] with j e u
  rw [argument_lift]
  exact e u

theorem chart_cubic {X : Mat 3} {b : Fin 3 → ℝ} (p : Support A B X b)
    (ht : b midRank < b topRank) (hr : b endRank < b midRank) :
    MomentChart p Bool ∧ (Commute X (diagReal b) → StableMass p) := by
  obtain ⟨q,hq,F,hf,vf⟩ := cubic_germ p ht hr
  have chart : MomentChart p Bool := by
    refine ⟨q,hq,F,hf,?_⟩
    filter_upwards [vf] with j e u
    have z : argument q j u = fun a => Option.elim a u (fun i => q i ^ j) := by
      funext i
      cases i <;> rfl
    rw [z]
    exact e u
  refine ⟨chart,fun h => ?_⟩
  obtain ⟨x,hx,rfl⟩ := diagonal_of_strict p ht hr h
  exact stable_diagonal p hx chart

theorem sorted_chart (p : Support A B X b) (hn : n ≤ 3)
    (hb : n = 3 → Function.Injective b) :
    ∃ (Z : Mat n) (w : Fin n → ℝ) (s : Support A B Z w), divergence s = divergence p ∧
      MomentChart s Bool ∧ (Commute Z (diagReal w) → StableMass s) := by
  rcases (show n ≤ 2 ∨ n = 3 by omega) with le|rfl
  · obtain ⟨_,_,s,e,_,g,t⟩ := small_germ p le
    exact ⟨_,_,s,e,chart_small s g,t⟩
  obtain ⟨σ,hs⟩ := rank_reorder b
  have inj := (hb rfl).comp (σ.injective.comp (rankIndex 3).injective)
  have a : (b ∘ σ) midRank < (b ∘ σ) topRank :=
    (hs (show (0 : Fin 3) ≤ 1 by decide)).lt_of_ne (inj.ne (by decide))
  have c : (b ∘ σ) endRank < (b ∘ σ) midRank :=
    (hs (show (1 : Fin 3) ≤ 2 by decide)).lt_of_ne (inj.ne (by decide))
  exact ⟨_,_,p.rebase σ,rebase_divergence p σ,chart_cubic (p.rebase σ) a c⟩

theorem positive_ranked (p : Support A B X b) (q : Support C D Y c)
    (hn : n ≤ 3) (hk : k ≤ 3)
    (hb : n = 3 → Function.Injective b) (hc : k = 3 → Function.Injective c)
    {l r : ℝ} (hl : 0 ≤ l) (hr : l < r)
    (h : ∀ u ∈ Set.Ioo l r, u ≠ 1 → divergence p u = divergence q u) :
    Both A B C D := by
  obtain ⟨_,_,s,es,gs,ts⟩ := sorted_chart p hn hb
  obtain ⟨_,_,t,et,gt,tt⟩ := sorted_chart q hk hc
  apply chart_comparison s t hn hk gs gt ts tt hl hr
  rwa [es,et]

end SpectralPairs
