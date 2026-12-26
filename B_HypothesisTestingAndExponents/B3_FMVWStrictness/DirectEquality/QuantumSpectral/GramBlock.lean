import QuantumSpectral.OrbitTest
import QuantumSpectral.PositiveUniform

noncomputable section
namespace QuantumSpectral.Positive
open Matrix
open scoped MatrixOrder ComplexOrder
variable {m : ℕ}

open ZeroInterDuality Set MeasureTheory Filter Topology
open scoped Matrix.Norms.Frobenius

variable {n : ℕ} {S T : Set (Space m)} {r : ℝ}

/-- A different polynomial is allowed for each input. The ceiling set is common. -/
def supports (S T : Set (Space m)) (n : ℕ) (r q : ℝ) : Prop :=
  ∀ X : Space m, X*Xᴴ ∈ S → ∃ p : Space m → ℂ, Homogeneous n p ∧
    (∀ Y ∈ gramSet (augmentedTests T r), ‖p Y‖ ≤ 1) ∧ q ≤ ‖p X‖^2

def polySuccess (S T : Set (Space m)) (n : ℕ) (r : ℝ) : ℝ :=
  sSup {q | supports S T n r q}

theorem poly_feasible (hs : StateFamily S) (ht : PositiveFamily T) (n : ℕ) (r : ℝ) :
    supports S T n r (separateBest S T n r) := by
  intro X hx
  obtain ⟨f,hf,lo,hi⟩ := best_realized (hs.single hx) ht n r
  obtain ⟨p,hp,e,b⟩ := trial_dual hf.trial X
  refine ⟨p,hp,?_,((separate_upper hs ht n r hx).trans (lo _ rfl)).trans_eq e.symm⟩
  rintro Y ⟨Z,hz,hy⟩
  have l : f Z ≤ 1 := by
    rcases hz with h|⟨A,hA,rfl⟩
    · exact (hf.bounds h.1 h.2).2
    · rw [hf.trial.exp_scale (ht.pos A hA)]
      exact (exp_equiv _ _ _).mpr (hi A hA)
  have t : ‖p Y‖^2 ≤ 1 := (b Y).trans ((hf.trial.order
    (posSemidef_self_mul_conjTranspose Y) (augmented_pos ht r ⟨Z,hz⟩) hy).trans l)
  nlinarith

theorem poly_block_bound (hs : StateFamily S) (ht : PositiveFamily T) (r : ℝ)
    {a : ℝ} (ha : 1 ≤ a)
    (cap : ∀ f : Space m → ℝ, Trial m n f →
      (∀ A ∈ flatStates m, f A ≤ 1) →
      ∃ g, Readout m n g ∧ ∀ Y : Space m, Y.PosSemidef → a * g Y = f Y) :
    separateBest S T n r ≤ polySuccess S T n r ∧
    polySuccess S T n r ≤ (Nat.multichoose (m^2) n : ℝ) * a * separateBest S T n r := by
  let D := (Nat.multichoose (m^2) n : ℝ)
  have hd : 0 < D := by
    have h := common_gap hs ht n r
    have k := (best_bounds hs ht n r).1
    by_contra! l
    exact ((k.trans_le h.1).trans_le h.2).not_ge (mul_nonpos_of_nonpos_of_nonneg l k.le)
  have hp := mul_pos hd (zero_lt_one.trans_le ha)
  have up : ∀ q, supports S T n r q → q ≤ D*a*separateBest S T n r := by
    intro q hq
    apply (div_le_iff₀' hp).mp
    apply le_csInf (hs.1.image _)
    rintro _ ⟨A,hA,rfl⟩
    obtain ⟨X,rfl⟩ := gram_root (hs.2 A hA).1
    obtain ⟨p,hp',b,e⟩ := hq X hA
    obtain ⟨f,hf,lo,hi⟩ := orbit_test hp'
    have ub (Y : Space m) (hY : Y ∈ augmentedTests T r) : f Y ≤ 1 := by
      apply hi _ (augmented_pos ht r ⟨Y,hY⟩)
      intro V eq
      exact pow_le_one₀ (norm_nonneg _) (b V ⟨Y,hY,eq.le⟩)
    obtain ⟨g,hg,k⟩ := cap f hf (fun Y hy => ub Y (Or.inl hy))
    refine StrongFeasible.le_best ⟨g,hg,?_,?_⟩ (hs.single hA)
    · rintro _ rfl
      apply (div_le_iff₀' hp).mpr
      rw [mul_assoc,k _ (hs.2 _ hA).1]
      exact e.trans (lo X)
    · intro Y hy
      have t := ub _ (Or.inr ⟨Y,hy,rfl⟩)
      rw [hf.exp_scale (ht.pos Y hy),← k _ (ht.pos Y hy)] at t
      exact (le_mul_of_one_le_left (hg.nonneg (ht.pos Y hy)) ha).trans ((exp_equiv n r _).mp t)
  have fe := poly_feasible hs ht n r
  exact ⟨le_csSup ⟨_,fun q hq => up q hq⟩ fe,
    csSup_le ⟨_,fe⟩ (fun q hq => up q hq)⟩

theorem poly_block (hs : StateFamily S) (ht : PositiveFamily T) (hn : 0 < n) (r : ℝ) :
    bestSuccess S T n r ≤ polySuccess S T n r ∧
    polySuccess S T n r ≤ ((n:ℝ)+1)^(4*m^2) * bestSuccess S T n r := by
  have h := poly_block_bound (n := n) hs ht r (a := overhead m n)
    (one_le_pow₀ (by simp)) (fun _ hf b => trial_cap hf (fun _ hz => hf.subunit hn b hz))
  have e := common_gap hs ht n r
  have k : (Nat.multichoose (m^2) n : ℝ) ≤ ((n:ℝ)+1)^(m^2) := by
    exact_mod_cast multichoose_bound m n
  refine ⟨e.1.trans h.1,h.2.trans ?_⟩
  have hb := (best_bounds hs ht n r).1
  have hs0 := hb.trans_le e.1
  unfold overhead
  apply le_trans (mul_le_mul (mul_le_mul_of_nonneg_right k (by positivity))
    (e.2.trans (mul_le_mul_of_nonneg_right k hb.le)) hs0.le (by positivity))
  rw [← mul_assoc,← pow_add,← pow_add,show m^2+2*m^2+m^2 = 4*m^2 by ring]

end QuantumSpectral.Positive
