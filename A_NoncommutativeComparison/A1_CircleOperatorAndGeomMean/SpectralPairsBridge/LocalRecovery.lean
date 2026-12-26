import SampleSeparation
import SmallGerm
noncomputable section
namespace SpectralPairs
open Matrix Filter Topology
open scoped MatrixOrder ComplexOrder

variable {m d n k : ℕ} {A B : Mat m} {C D : Mat d} {X : Mat n} {Y : Mat k}
    {b : Fin n → ℝ} {c : Fin k → ℝ}

def MomentChart (p : Support A B X b) (I : Type) [Fintype I] : Prop :=
  ∃ q : I → ℝ, (∀ i, q i ∈ Set.Ioo (0:ℝ) 1) ∧
    ∃ F : (Option I → ℝ) → ℝ, AnalyticAt ℝ F 0 ∧
      ∀ᶠ j : ℕ in atTop, ∀ u : ℝ, F (argument q j u) = moment b (atoms p j) u

theorem unit_chart (p : Support A B X b) (h : MomentGerm p) : MomentChart p Unit := by
  obtain ⟨q,hq,lq,F,hf,val⟩ := h
  refine ⟨fun _ => q,fun _ => ⟨hq,lq⟩,F,hf,Eventually.of_forall fun j u => ?_⟩
  have e : argument (fun _ : Unit => q) j u = fun a => Option.elim a u (fun _ => q^j) := by
    funext i
    cases i <;> rfl
  rw [e]
  exact val j u

theorem inverse_samples (p : Support A B X b) (q : Support C D Y c)
    {l r : ℝ} (hl : 0 ≤ l) (hr : l < r)
    (h : ∀ u ∈ Set.Ioo l r, u ≠ 1 → divergence p u = divergence q u) :
    ∀ᶠ j : ℕ in atTop, moment b (atoms p j) (j:ℝ)⁻¹ = moment c (atoms q j) (j:ℝ)⁻¹ := by
  obtain ⟨a,z,ha,hz,e⟩ := moment_interval p q hl hr h
  obtain ⟨u,hu⟩ := Set.nonempty_Ioo.mpr hz
  have eq := (curve_analytic p).eqOn_of_preconnected_of_eventuallyEq (curve_analytic q)
    isPreconnected_Ioi (show u ∈ Set.Ioi 0 from ha.trans_lt hu.1)
    (e.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hu))
  filter_upwards [eventually_gt_atTop 0] with j hj
  rw [← curve_at p hj, ← curve_at q hj]
  exact eq (show 0 < (j:ℝ)⁻¹ by positivity)

theorem mass_of_charts {I J : Type} [Fintype I] [Fintype J]
    (p : Support A B X b) (q : Support C D Y c)
    (hp : MomentChart p I) (hq : MomentChart q J)
    {l r : ℝ} (hl : 0 ≤ l) (hr : l < r)
    (h : ∀ u ∈ Set.Ioo l r, u ≠ 1 → divergence p u = divergence q u) :
    ∀ᶠ j : ℕ in atTop, mass b (atoms p j) = mass c (atoms q j) := by
  obtain ⟨v,hv,F,hf,vf⟩ := hp
  obtain ⟨w,hw,G,hg,wg⟩ := hq
  have hz : ∀ᶠ j : ℕ in atTop, F (argument v j (j:ℝ)⁻¹) = G (argument w j (j:ℝ)⁻¹) := by
    filter_upwards [inverse_samples p q hl hr h,vf,wg] with j e e1 e2
    rw [e1,e2,e]
  obtain ⟨ρ,pos,eq⟩ := pair_samples hv hw hf hg hz
  filter_upwards [eq,vf,wg] with j hj h1 h2
  apply mass_of_interval (atoms_pos p j) (atoms_pos q j) pos
  intro u hu
  rw [← h1,← h2]
  exact hj u ((abs_of_pos hu.1).le.trans hu.2.le)

theorem transfer_static (p : Support A B X b) (q : Support C D Y c)
    (hn : n ≤ 3) (hk : k ≤ 3) (st : StableMass q)
    (e : ∀ᶠ j in atTop, mass b (atoms p j) = mass c (atoms q j)) : Both A B C D := by
  obtain ⟨x,_,t⟩ := st
  have f : ∀ᶠ j in atTop, mass b (atoms p j) = mass c x := by
    filter_upwards [e,t] with j h1 h2
    exact h1.trans h2
  exact (static_match p hn q.positive f.frequently).trans
    (static_match q hk q.positive t.frequently).symm

theorem chart_comparison {I J : Type} [Fintype I] [Fintype J]
    (p : Support A B X b) (q : Support C D Y c)
    (hn : n ≤ 3) (hk : k ≤ 3)
    (hp : MomentChart p I) (hq : MomentChart q J)
    (sp : Commute X (diagReal b) → StableMass p)
    (sq : Commute Y (diagReal c) → StableMass q)
    {l r : ℝ} (hl : 0 ≤ l) (hr : l < r)
    (h : ∀ u ∈ Set.Ioo l r, u ≠ 1 → divergence p u = divergence q u) :
    Both A B C D := by
  have e := mass_of_charts p q hp hq hl hr h
  have f := e.mono fun j hj => hj.symm
  rcases le_total k n with le|le
  · by_cases a : Commute X (diagReal b)
    · exact (transfer_static q p hk hn (sp a) f).symm
    exact (noncommuting_atoms p q hn le a e).2
  by_cases a : Commute Y (diagReal c)
  · exact transfer_static p q hn hk (sq a) e
  exact (noncommuting_atoms q p hk le a f).2.symm

theorem positive_two (p : Support A B X b) (q : Support C D Y c)
    (hn : n ≤ 2) (hk : k ≤ 2)
    {l r : ℝ} (hl : 0 ≤ l) (hr : l < r)
    (h : ∀ u ∈ Set.Ioo l r, u ≠ 1 → divergence p u = divergence q u) :
    Both A B C D := by
  obtain ⟨_,_,s,es,_,gs,ts⟩ := small_germ p hn
  obtain ⟨_,_,t,et,_,gt,tt⟩ := small_germ q hk
  apply chart_comparison s t (by omega) (by omega) (unit_chart s gs) (unit_chart t gt)
    ts tt hl hr
  rwa [es,et]

end SpectralPairs
