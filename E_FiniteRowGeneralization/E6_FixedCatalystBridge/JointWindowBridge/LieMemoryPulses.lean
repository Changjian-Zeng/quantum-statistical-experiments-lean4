import RealOrbit
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.Deriv.Star

noncomputable section
namespace LieMemory
open Matrix Module Filter Topology
open scoped Matrix.Norms.Frobenius

variable {d : ℕ} {W V : Submodule ℝ (Space d)} {T S : Set (Space d)} {U : Space d}

theorem action_reverse (X Y : Space d) : action X Y = -action Y X := by
  change Complex.I • (X*Y-Y*X) = -(Complex.I • (Y*X-X*Y))
  rw [← smul_neg,neg_sub]

theorem action_nested (X Y Z : Space d) :
    action (action X Y) Z = action X (action Y Z) - action Y (action X Z) := by
  change Complex.I • ((Complex.I • (X*Y-Y*X))*Z - Z*(Complex.I • (X*Y-Y*X))) =
    Complex.I • (X*(Complex.I • (Y*Z-Z*Y)) - (Complex.I • (Y*Z-Z*Y))*X) -
      Complex.I • (Y*(Complex.I • (X*Z-Z*X)) - (Complex.I • (X*Z-Z*X))*Y)
  simp only [Matrix.smul_mul,Matrix.mul_smul,← smul_sub]
  congr 2
  noncomm_ring

def invariantPart (V : Submodule ℝ (Space d)) : Submodule ℝ (Space d) where
  carrier := {X | X ∈ V ∧ ∀ Y ∈ V, action X Y ∈ V}
  zero_mem' := ⟨V.zero_mem,fun Y _ => by rw [action_reverse,map_zero,neg_zero]; exact V.zero_mem⟩
  add_mem' := by
    intro X Y hx hy
    refine ⟨V.add_mem hx.1 hy.1,fun Z hz => ?_⟩
    rw [action_reverse,map_add,neg_add,← action_reverse,← action_reverse]
    exact V.add_mem (hx.2 Z hz) (hy.2 Z hz)
  smul_mem' := by
    intro r X hx
    refine ⟨V.smul_mem r hx.1,fun Y hy => ?_⟩
    rw [action_reverse,map_smul,← smul_neg,← action_reverse]
    exact V.smul_mem r (hx.2 Y hy)

theorem invariant_closed (V : Submodule ℝ (Space d)) : ClosedUnderAction (invariantPart V) := by
  intro X hx Y hy
  refine ⟨hx.2 _ hy.1,fun Z hz => ?_⟩
  rw [action_nested]
  exact V.sub_mem (hx.2 _ (hy.2 _ hz)) (hy.2 _ (hx.2 _ hz))

theorem generated_subset (hs : S ⊆ V) (ha : ∀ X ∈ S, ∀ Y ∈ V, action X Y ∈ V) :
    hull S ≤ V := by
  have h : S ⊆ invariantPart V := fun X hx => ⟨hs hx,ha X hx⟩
  exact fun _ hx => (hx _ (invariant_closed V) h).1

def stringCore (T : Set (Space d)) (U : Space d) (V : Submodule ℝ (Space d)) :
    Submodule ℝ (Space d) where
  carrier := {X | ∀ Q ∈ Submonoid.closure T, (Q*U)ᴴ * X * (Q*U) ∈ V}
  zero_mem' := fun _ _ => by simp
  add_mem' := by
    intro X Y hx hy Q hq
    rw [Matrix.mul_add,Matrix.add_mul]
    exact V.add_mem (hx Q hq) (hy Q hq)
  smul_mem' := by
    intro r X hx Q hq
    rw [Matrix.mul_smul,Matrix.smul_mul]
    exact V.smul_mem r (hx Q hq)

theorem string_prepend {X A : Space d} (hx : X ∈ stringCore T U V) (ha : A ∈ T) :
    Aᴴ*X*A ∈ stringCore T U V := by
  intro Q hq
  have h := hx (A*Q) ((Submonoid.closure T).mul_mem (Submonoid.subset_closure ha) hq)
  simpa only [conjTranspose_mul,Matrix.mul_assoc] using h

def jumpDirections (T : Set (Space d)) : Set (Space d) :=
  {X | X.IsHermitian ∧ ∃ A : ℝ → Space d, A 0 = 1 ∧
    HasDerivWithinAt A (Complex.I • ((1/2:ℝ) • X)) (Set.Ioi 0) 0 ∧
      ∀ᶠ t in 𝓝[>] (0:ℝ), A t ∈ T}

theorem one_sided_mem {f : ℝ → Space d} {Z : Space d}
    (h : HasDerivWithinAt f Z (Set.Ioi 0) 0)
    (h0 : f 0 ∈ V) (hf : ∀ᶠ t in 𝓝[>] (0:ℝ), f t ∈ V) : Z ∈ V := by
  have ht := (hasDerivWithinAt_iff_tendsto_slope' (by simp : (0:ℝ) ∉ Set.Ioi 0)).mp h
  apply V.isClosed_of_finiteDimensional.mem_of_tendsto ht
  filter_upwards [hf] with t hmem
  rw [slope_def_module]
  exact V.smul_mem _ (V.sub_mem hmem h0)

theorem string_derivative {X Y : Space d} (hx : X ∈ jumpDirections T)
    (hy : Y ∈ stringCore T U V) : action Y X ∈ stringCore T U V := by
  obtain ⟨herm,A,h0,ha,ht⟩ := hx
  let Z := (1/2:ℝ) • X
  have hz : Z.IsHermitian := herm.smul (by simp [IsSelfAdjoint])
  have adj : HasDerivWithinAt (fun t => (A t)ᴴ) (Complex.I • Z)ᴴ (Set.Ioi 0) 0 := ha.star
  have h : HasDerivWithinAt (fun t => (A t)ᴴ * Y * A t) (action Y Z) (Set.Ioi 0) 0 := by
    have h1 := (adj.mul_const Y).mul ha
    change HasDerivWithinAt _ ((Complex.I • Z)ᴴ * Y * A 0 + (A 0)ᴴ * Y * (Complex.I • Z)) _ _ at h1
    rw [h0,conjTranspose_one,Matrix.one_mul,Matrix.mul_one,conjTranspose_smul,
      hz.eq,Complex.star_def,Complex.conj_I,neg_smul,Matrix.neg_mul,Matrix.smul_mul,
      Matrix.mul_smul,add_comm,← sub_eq_add_neg,← smul_sub] at h1
    exact h1
  have hh : action Y Z ∈ stringCore T U V := one_sided_mem h
    (by simpa only [h0,conjTranspose_one,Matrix.one_mul,Matrix.mul_one])
    (ht.mono fun _ e => string_prepend hy e)
  have hl := (stringCore T U V).smul_mem (2:ℝ) hh
  unfold Z at hl
  rw [map_smul,smul_smul,show (2:ℝ)*(1/2) = 1 by norm_num,one_smul] at hl
  exact hl

theorem close_generators {P : Submodule ℝ (Space d)} (Y : Space d)
    (hy : ∀ X ∈ jumpDirections T, action Y X ∈ P) :
    ∀ X ∈ closure (jumpDirections T), action Y X ∈ P := by
  let L := P.comap (action Y)
  have h : jumpDirections T ⊆ L := fun X hx => hy X hx
  have hm : closure (jumpDirections T) ⊆ L := L.isClosed_of_finiteDimensional.closure_subset_iff.mpr h
  exact fun _ hx => hm hx

theorem all_nested_directions (hs : S ⊆ closure (jumpDirections T))
    (h : ∀ X ∈ S, ∀ Q ∈ Submonoid.closure T, (Q*U)ᴴ * X * (Q*U) ∈ V) :
    hull S ≤ stringCore T U V := by
  refine generated_subset (fun X hx => h X hx) ?_
  intro X hx Y hy
  have h1 := close_generators (P := stringCore T U V) (T := T) Y
    (fun _ e => string_derivative e hy) X (hs hx)
  rw [action_reverse]
  exact (stringCore T U V).neg_mem h1

theorem pulse_generation (hs : S ⊆ closure (jumpDirections T))
    (h : ∀ X ∈ S, ∀ Q ∈ Submonoid.closure T, (Q*U)ᴴ * X * (Q*U) ∈ V)
    (hu : Uᴴ * U = 1) (hn : ∀ X ∈ hull S, U * X * Uᴴ ∈ hull S)
    (hv : V ≤ hull S) : V = hull S := by
  refine le_antisymm hv ?_
  intro X hx
  have e := all_nested_directions hs h (hn X hx) 1 (Submonoid.closure T).one_mem
  rw [Matrix.one_mul,← Matrix.mul_assoc,← Matrix.mul_assoc,hu,Matrix.one_mul,
    Matrix.mul_assoc,hu,Matrix.mul_one] at e
  exact e

end LieMemory
