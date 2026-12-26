import ComplexForm
noncomputable section
namespace LieMemory
open Matrix Module
variable {d : ℕ} {V : Submodule ℝ (Space d)} {X Z : Space d}

theorem adjoint_mem (hh : V ≤ hermitianPart d) (hx : X ∈ complexForm V) :
    Xᴴ ∈ complexForm V := by
  obtain ⟨a,ha,b,hb,rfl⟩ := split_parts hx
  rw [conjTranspose_add,conjTranspose_smul,(show a.IsHermitian from hh ha).eq,
    (show b.IsHermitian from hh hb).eq]
  exact Submodule.add_mem _ (real_part_mem ha) (Submodule.smul_mem _ _ (real_part_mem hb))

theorem opposite (hh : V ≤ hermitianPart d) (cl : ClosedUnderAction V) (hz : Z ∈ V)
    {r s : ℝ} (e : s = -r) (x : complexForm V)
    (hx : x ∈ (restrictedAd cl hz).eigenspace (r : ℂ)) :
    (⟨(x : Space d)ᴴ,adjoint_mem hh x.property⟩ : complexForm V) ∈
      (restrictedAd cl hz).eigenspace (s : ℂ) := by
  have h : Z * (x : Space d) - (x : Space d) * Z = (r : ℂ) • (x : Space d) :=
    congrArg Subtype.val (Module.End.mem_eigenspace_iff.mp hx)
  have t := congrArg Matrix.conjTranspose h
  rw [conjTranspose_sub,conjTranspose_mul,conjTranspose_mul,
      (show Z.IsHermitian from hh hz).eq,conjTranspose_smul,Complex.star_def,
      Complex.conj_ofReal] at t
  apply Module.End.mem_eigenspace_iff.mpr
  apply Subtype.ext
  change Z * (x : Space d)ᴴ - (x : Space d)ᴴ * Z = (s : ℂ) • (x : Space d)ᴴ
  rw [e,Complex.ofReal_neg,neg_smul,← t,neg_sub]

theorem same_dimension {P Q : Type} [AddCommGroup P] [AddCommGroup Q]
    [Module ℂ P] [Module ℂ Q] [Module ℝ P] [Module ℝ Q] [IsScalarTower ℝ ℂ P] [IsScalarTower ℝ ℂ Q]
    (f : P ≃ₗ[ℝ] Q) : finrank ℂ P = finrank ℂ Q := by
  have eq := f.finrank_eq
  rw [← finrank_mul_finrank ℝ ℂ P,← finrank_mul_finrank ℝ ℂ Q,Complex.finrank_real_complex] at eq
  omega

set_option maxHeartbeats 2200000 in
theorem opposite_dimensions (hh : V ≤ hermitianPart d) (cl : ClosedUnderAction V)
    (hz : Z ∈ V) (r : ℝ) :
    finrank ℂ ((restrictedAd cl hz).eigenspace (r : ℂ)) =
      finrank ℂ ((restrictedAd cl hz).eigenspace ((-r : ℝ) : ℂ)) := by
  let P := (restrictedAd cl hz).eigenspace (r : ℂ)
  let Q := (restrictedAd cl hz).eigenspace ((-r : ℝ) : ℂ)
  let f : P ≃ₗ[ℝ] Q := {
    toFun x := ⟨_,opposite hh cl hz rfl x.val x.property⟩
    invFun x := ⟨_,opposite hh cl hz (neg_neg r).symm x.val x.property⟩
    left_inv x := Subtype.ext (Subtype.ext (conjTranspose_conjTranspose _))
    right_inv x := Subtype.ext (Subtype.ext (conjTranspose_conjTranspose _))
    map_add' x y := Subtype.ext (Subtype.ext (conjTranspose_add _ _))
    map_smul' t x := by
      apply Subtype.ext
      apply Subtype.ext
      change (t • (x.val.val : Space d))ᴴ = t • (x.val.val : Space d)ᴴ
      rw [conjTranspose_smul,star_trivial] }
  exact same_dimension (P := P) (Q := Q) f

theorem opposite_counts {n : ℕ} (ω : Fin n → ℝ)
    (pairs : ∀ r : ℝ, (Finset.univ.filter fun i => ω i = r).card =
      (Finset.univ.filter fun i => ω i = -r).card) :
    (Finset.univ.filter fun i => ω i < 0).card = (Finset.univ.filter fun i => 0 < ω i).card := by
  let L := (Finset.univ : Finset (Fin n)).val
  have h : Multiset.map ω L = Multiset.map (fun i => -ω i) L := by
    apply Multiset.ext.mpr
    intro r
    rw [Multiset.count_eq_card_filter_eq,Multiset.count_eq_card_filter_eq,
      Multiset.filter_map,Multiset.filter_map,Multiset.card_map,Multiset.card_map]
    have e₁ : ((fun x => r = x) ∘ ω) = (fun i => ω i = r) :=
      funext fun _ => propext eq_comm
    have e₂ : ((fun x => r = x) ∘ (fun i => -ω i)) = (fun i => ω i = -r) :=
      funext fun i => propext (by simp only [Function.comp_apply]; constructor <;> intro h <;> linarith)
    simpa only [e₁,e₂,Finset.card_def,Finset.filter_val,L] using pairs r
  have e := congrArg (fun s : Multiset ℝ => (s.filter (fun x => x < 0)).card) h
  simpa only [Multiset.filter_map,Multiset.card_map,Function.comp_def,
    neg_lt_zero,Finset.card_def,Finset.filter_val,L] using e

theorem rank_by_sign {n : ℕ} (ω : Fin n → ℝ)
    (same : (Finset.univ.filter fun i => ω i < 0).card = (Finset.univ.filter fun i => 0 < ω i).card)
    {k : ℕ} (zero : k + (Finset.univ.filter fun i => ω i = 0).card = n) :
    2 * Fintype.card {i // ω i < 0} = k := by
  have a := Finset.card_filter_add_card_filter_not (s := Finset.univ) (fun i => ω i < 0)
  have b := Finset.card_filter_add_card_filter_not
    (s := Finset.univ.filter fun i => 0 ≤ ω i) (fun i => 0 < ω i)
  have eq : (fun i => 0 ≤ ω i ∧ ¬ 0 < ω i) = (fun i => ω i = 0) := by
    funext i
    exact propext (by simp [le_antisymm_iff,and_comm])
  simp only [not_lt,Finset.card_univ,Fintype.card_fin] at a
  simp only [Finset.filter_filter,eq,and_iff_right_of_imp le_of_lt] at b
  rw [Fintype.card_subtype]
  omega

end LieMemory
