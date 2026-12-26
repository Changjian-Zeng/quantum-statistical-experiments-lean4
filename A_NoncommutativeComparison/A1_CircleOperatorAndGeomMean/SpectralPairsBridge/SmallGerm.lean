import StaticOrder
noncomputable section
namespace SpectralPairs
open Matrix Filter Topology
open scoped MatrixOrder ComplexOrder

variable {m n : ℕ} {A B : Mat m} {X : Mat n} {b : Fin n → ℝ}

def MomentGerm (p : Support A B X b) : Prop :=
  ∃ q : ℝ, 0 < q ∧ q < 1 ∧ ∃ F : (Option Unit → ℝ) → ℝ, AnalyticAt ℝ F 0 ∧
    ∀ j : ℕ, ∀ u : ℝ, F (fun a => Option.elim a u (fun _ => q^j)) =
      moment b (atoms p j) u

def StableMass (p : Support A B X b) : Prop :=
  ∃ x : Fin n → ℝ, (∀ i, 0 < x i) ∧ ∀ᶠ j in atTop, mass b (atoms p j) = mass b x

theorem constant_germ (p : Support A B X b) (he : ∀ j : ℕ, atoms p j = atoms p 0) :
    MomentGerm p ∧ StableMass p := by
  have t : AnalyticAt ℝ (fun z : Option Unit → ℝ => z none) 0 :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Option Unit => ℝ) none).analyticAt 0
  refine ⟨⟨1/2,by norm_num,by norm_num,fun z => moment b (atoms p 0) (z none), ?_,?_⟩,
    atoms p 0, atoms_pos p 0, Eventually.of_forall fun j => congrArg (mass b) (he j)⟩
  · exact (analytic_moment _ _ _ (Set.mem_univ _)).comp t
  · intro j u
    rw [he j]
    rfl

theorem ordered_germ (p : Support A B X b) (hn : n ≤ 2) (hs : Antitone (b ∘ rankIndex n)) :
    MomentGerm p ∧ (Commute X (diagReal b) → StableMass p) := by
  rcases (show n ≤ 1 ∨ n = 2 by omega) with e|rfl
  · have u := constant_germ p (single_atoms p e)
    exact ⟨u.1, fun _ => u.2⟩
  rcases (show b lo ≤ b hi from hs (show (0 : Fin 2) ≤ 1 by decide)).eq_or_lt with eq|lt
  · have u := constant_germ p (constant_atoms p eq)
    exact ⟨u.1, fun _ => u.2⟩
  refine ⟨⟨b lo / b hi, binary_germ p lt⟩, fun h => ?_⟩
  exact ⟨_, normalized_pos p, (eventually_constant p lt h).mono fun _ e => congrArg (mass b) e⟩

theorem small_germ (p : Support A B X b) (hn : n ≤ 2) :
    ∃ (Y : Mat n) (c : Fin n → ℝ) (s : Support A B Y c), divergence s = divergence p ∧
      (Commute Y (diagReal c) ↔ Commute X (diagReal b)) ∧
      MomentGerm s ∧ (Commute Y (diagReal c) → StableMass s) := by
  obtain ⟨σ,hσ⟩ := rank_reorder b
  exact ⟨_,_,p.rebase σ, rebase_divergence p σ, rebase_commute X b σ,
    ordered_germ (p.rebase σ) hn hσ⟩

end SpectralPairs
