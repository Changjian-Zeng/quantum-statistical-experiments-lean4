import RegularSlice
noncomputable section
namespace LieMemory
open Matrix Module BlockDiagMemory
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator

variable {d h p : ℕ} {W : Submodule ℝ (Space d)} {L : Space d} {X : Fin h → Space d}

theorem independent_orbit (rank : degree W L = p) :
    ∃ Y : Fin p → W, LinearIndependent ℝ (fun j => action (Y j).val L) := by
  let R := orbit W L
  let b := finBasisOfFinrankEq ℝ R rank
  have lift : ∀ j, ∃ Y : W, action L Y.val = (b j : Space d) := by
    intro j
    obtain ⟨y,hy,e⟩ := (b j).property
    exact ⟨⟨y,hy⟩,e⟩
  choose Y hY using lift
  refine ⟨Y,?_⟩
  have eq : (fun j => action (Y j).val L) = -(R.subtype ∘ b) := by
    funext j
    rw [swap_action,hY]
    rfl
  rw [eq]
  exact (b.linearIndependent.map' R.subtype R.ker_subtype).neg

theorem slice_hermitian (X : Fin h → Space d) (a : Fin h) (w : directions X a) :
    (anchor (X a) + w.val).IsHermitian := by
  have ha : anchor (X a) ∈ hull (generators X a) := hull_includes _ (Set.mem_insert _ _)
  have hw : w.val ∈ hull (generators X a) := stable_subset _ _ w.property
  exact generated_hermitian X a ((hull (generators X a)).add_mem ha hw)

theorem slice_rank_bound (X : Fin h → Space d) (a : Fin h) (w : directions X a) :
    degree (directions X a) (gibbs (anchor (X a) + w.val)) ≤ 2 * exponent X a := by
  rw [gibbs_degree _ (slice_hermitian X a w)]
  exact (logarithmic_peak X a).2 w.val w.property

theorem gibbs_open_rank (hf : ∀ i, IsFaithfulState (X i)) (a : Fin h)
    (U : Set (directions X a)) (op : IsOpen U) (ne : U.Nonempty) :
    ∃ w ∈ U, let σ := gibbs (anchor (X a) + w.val)
      IsFaithfulState σ ∧
      degree (directions X a) (anchor (X a) + w.val) = 2 * exponent X a ∧
      degree (directions X a) σ = 2 * exponent X a ∧
      ∃ Y : Fin (2 * exponent X a) → directions X a,
        LinearIndependent ℝ (fun j => action (Y j).val σ) := by
  have hd : d ≠ 0 := by
    intro hd
    subst d
    have e := (hf a).2
    simp [Matrix.trace] at e
  let _ : NeZero d := ⟨hd⟩
  obtain ⟨⟨z,hz,eq⟩,upper⟩ := logarithmic_peak X a
  obtain ⟨w,hw,bd⟩ := regular_in_open (anchor (X a)) U op ne ⟨z,hz⟩
  have rank : degree (directions X a) (anchor (X a) + w.val) = 2 * exponent X a :=
    Nat.le_antisymm (upper _ w.property) (eq.symm.trans_le bd)
  have hL := slice_hermitian X a w
  have σrank := (gibbs_degree (directions X a) hL).trans rank
  exact ⟨w,hw,gibbs_faithful hL,rank,σrank,independent_orbit σrank⟩

end LieMemory
