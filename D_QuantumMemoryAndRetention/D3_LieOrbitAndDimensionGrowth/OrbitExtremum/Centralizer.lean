import Parity

noncomputable section
namespace LieMemory
open Matrix Module Filter Topology
open scoped Matrix.Norms.L2Operator
variable {d : ℕ} {V : Submodule ℝ (Space d)} {Z X Y : Space d}

theorem pencil (Z Y X : Space d) (t : ℝ) :
    action (Z + t • Y) X = action Z X + t • action Y X := by
  change Complex.I • ((Z + t • Y)*X-X*(Z + t • Y)) =
    Complex.I • (Z*X-X*Z) + t • Complex.I • (Y*X-X*Y)
  rw [Matrix.add_mul,Matrix.mul_add,Matrix.smul_mul,Matrix.mul_smul,
    add_sub_add_comm,← smul_sub,smul_add,smul_comm Complex.I t]

theorem vanishing_action (Z X : Space d) : action Z X = 0 ↔ Commute Z X := by
  change Complex.I • (Z*X-X*Z) = 0 ↔ Z*X = X*Z
  rw [smul_eq_zero, or_iff_right Complex.I_ne_zero, sub_eq_zero]

theorem maximal_direction (hz : Z ∈ V) (hm : degree V Z = peak V)
    (hx : X ∈ V) (hy : Y ∈ V) (hZX : Commute Z X) :
    action Y X ∈ orbit V Z := by
  by_contra h
  let R := orbit V Z
  let n := finrank ℝ R
  let b := finBasis ℝ R
  have pre : ∀ i : Fin n, ∃ W ∈ V, action Z W = (b i : Space d) :=
    fun i => (b i).property
  choose W hw ew using pre
  let D : ℝ → Option (Fin n) → Space d := fun t j =>
    j.elim (action Y X) (fun i => (b i : Space d) + t • action Y (W i))
  have base : LinearIndependent ℝ (D 0) := by
    have e : D 0 ∘ some = R.subtype ∘ b := by
      ext i : 1
      simp [D]
    rw [linearIndependent_option, e]
    refine ⟨b.linearIndependent.map' R.subtype R.ker_subtype, ?_⟩
    have inc : Submodule.span ℝ (Set.range (R.subtype ∘ b)) ≤ R := by
      apply Submodule.span_le.mpr
      rintro _ ⟨i,rfl⟩
      exact (b i).property
    exact fun hm => h (inc hm)
  have cont : Continuous D := by
    apply continuous_pi
    rintro (_|i)
    · exact continuous_const
    · exact continuous_const.add (continuous_id.smul continuous_const)
  have around : ∀ᶠ t in 𝓝[≠] (0 : ℝ), LinearIndependent ℝ (D t) :=
    (tendsto_nhdsWithin_of_tendsto_nhds (cont.tendsto 0)).eventually base.eventually
  have ne : ∀ᶠ t in 𝓝[≠] (0 : ℝ), t ≠ 0 := self_mem_nhdsWithin
  obtain ⟨t,ht,ht0⟩ := (around.and ne).exists
  let S := orbit V (Z + t • Y)
  have mem : ∀ j, D t j ∈ S := by
    rintro (_|i)
    · have w : t • action Y X ∈ S := by
        refine ⟨X,hx,?_⟩
        rw [pencil, (vanishing_action Z X).mpr hZX,zero_add]
      have mul := S.smul_mem t⁻¹ w
      rw [inv_smul_smul₀ ht0] at mul
      exact mul
    · refine ⟨W i,hw i,?_⟩
      rw [pencil,ew i]
      rfl
  let g : Option (Fin n) → S := fun j => ⟨D t j,mem j⟩
  have li : LinearIndependent ℝ g := LinearIndependent.of_comp S.subtype ht
  have bigger := li.fintype_card_le_finrank
  rw [Fintype.card_option,Fintype.card_fin] at bigger
  have bound : finrank ℝ S ≤ n := (degree_le (V := V) (V.add_mem hz (V.smul_mem t hy))).trans_eq hm.symm
  exact (Nat.not_succ_le_self n) (bigger.trans bound)

theorem maximal_centralizer_abelian (cl : ClosedUnderAction V) (hh : V ≤ hermitianPart d)
    (hz : Z ∈ V) (hm : degree V Z = peak V)
    (hx : X ∈ V) (hy : Y ∈ V) (hZX : Commute Z X) (hZY : Commute Z Y) :
    Commute X Y := by
  apply Commute.symm
  apply (vanishing_action Y X).mp
  apply self_pair_zero (hh (cl Y hy X hx))
  have ker : action Z (action Y X) = 0 :=
    (vanishing_action Z _).mpr
      (((hZY.mul_right hZX).sub_right (hZX.mul_right hZY)).smul_right Complex.I)
  obtain ⟨W,_,e⟩ := maximal_direction hz hm hx hy hZX
  rw [← e,skew_trace,e,ker,Matrix.mul_zero,trace_zero,neg_zero]
  rfl

end LieMemory
