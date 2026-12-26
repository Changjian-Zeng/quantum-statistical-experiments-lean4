import LieMemoryLimits
import StableSpace
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.Exponential

noncomputable section
namespace LieMemory
open Matrix Module Filter Topology NormedSpace
open scoped Matrix.Norms.Frobenius

variable {d : ℕ} {H : Space d} {S : Set (Space d)}

def turn (H : Space d) (t : ℝ) : Space d := exp (t • (Complex.I • ((1/2:ℝ) • H)))

def swept (H : Space d) (S : Set (Space d)) : Set (Space d) :=
  {Y | ∃ X ∈ S, ∃ t : ℝ, Y = (turn H t)ᴴ * X * turn H t}

theorem turn_zero (H : Space d) : turn H 0 = 1 := by simp [turn]

theorem turn_add (H : Space d) (s t : ℝ) : turn H (s+t) = turn H s * turn H t := by
  unfold turn
  rw [add_smul]
  exact NormedSpace.exp_add_of_commute (((Commute.refl (Complex.I • ((1/2:ℝ) • H))).smul_left s).smul_right t)

theorem turn_word (H : Space d) {Q : Space d} (hq : Q ∈ Submonoid.closure (Set.range (turn H))) :
    ∃ t, turn H t = Q := by
  induction hq using Submonoid.closure_induction_right with
  | one => exact ⟨0,turn_zero H⟩
  | mul_right Q _ A ha ih =>
    obtain ⟨s,rfl⟩ := ih
    obtain ⟨t,rfl⟩ := ha
    exact ⟨s+t,turn_add H s t⟩

theorem turn_jump (hh : H.IsHermitian) : H ∈ jumpDirections (Set.range (turn H)) := by
  refine ⟨hh,turn H,turn_zero H,?_,Eventually.of_forall (fun t => Set.mem_range_self t)⟩
  apply HasDerivAt.hasDerivWithinAt
  simpa only [turn,zero_smul,exp_zero,Matrix.one_mul] using!
    (hasDerivAt_exp_smul_const (Complex.I • ((1/2:ℝ) • H)) (0:ℝ))

theorem swept_action (hh : H.IsHermitian) {X : Space d} (hx : X ∈ swept H S) :
    action H X ∈ hull (swept H S) := by
  have hm : X ∈ stringCore (Set.range (turn H)) 1 (hull (swept H S)) := by
    intro Q hq
    obtain ⟨u,rfl⟩ := turn_word H hq
    obtain ⟨Y,hy,t,rfl⟩ := hx
    refine hull_includes _ ⟨Y,hy,t+u,?_⟩
    simp only [turn_add,conjTranspose_mul,Matrix.mul_one,Matrix.mul_assoc]
  have h0 := string_derivative (turn_jump hh) hm 1 (Submonoid.closure _).one_mem
  rw [Matrix.one_mul,conjTranspose_one,Matrix.one_mul,Matrix.mul_one] at h0
  rw [action_reverse]
  exact (hull (swept H S)).neg_mem h0

theorem swept_stable (hh : H.IsHermitian) (S : Set (Space d)) : Stable H (hull (swept H S)) := by
  let W := hull (swept H S)
  let L := W ⊓ W.comap (action H)
  have cl : ClosedUnderAction L := by
    intro X hx Y hy
    refine ⟨hull_closed _ _ hx.1 _ hy.1,?_⟩
    change action H (action X Y) ∈ W
    have he := action_nested H X Y
    rw [show action H (action X Y) = action (action H X) Y + action X (action H Y)
      from (sub_eq_iff_eq_add.mp he.symm)]
    exact W.add_mem (hull_closed _ _ hx.2 _ hy.1) (hull_closed _ _ hx.1 _ hy.2)
  have hs : swept H S ⊆ L := fun _ h => ⟨hull_includes _ h,swept_action hh h⟩
  exact fun _ hx => (hx L cl hs).2

theorem stable_from_turns (hh : H.IsHermitian) (S : Set (Space d)) :
    stableHull H S ≤ hull (swept H S) := by
  have hs : S ⊆ hull (swept H S) := by
    intro X hx
    exact hull_includes _ ⟨X,hx,0,by simp [turn_zero]⟩
  exact fun _ hx => hx _ (hull_closed _) (swept_stable hh S) hs

theorem turns_generate {F : Type} {V : F → Submodule ℝ (Space d)}
    {U : F → Space d} {T : Set (Space d)} (hh : H.IsHermitian)
    (base : EndLimit (swept H S) V U) (added : AddedLimit T V U)
    (hs : swept H S ⊆ closure (jumpDirections T)) {f : F} (hf : maximalFamily V f)
    (hu : (U f)ᴴ * U f = 1)
    (hn : ∀ X ∈ stableHull H S, U f * X * (U f)ᴴ ∈ stableHull H S)
    (hv : V f ≤ stableHull H S) : V f = stableHull H S := by
  refine le_antisymm hv ?_
  intro X hx
  have he := all_nested_directions hs (limit_words base added hf)
    (stable_from_turns hh S (hn X hx)) 1 (Submonoid.closure T).one_mem
  rw [Matrix.one_mul,← Matrix.mul_assoc,← Matrix.mul_assoc,hu,Matrix.one_mul,
    Matrix.mul_assoc,hu,Matrix.mul_one] at he
  exact he

def rowTurns {h : ℕ} (X : Fin h → Space d) (a : Fin h) :=
  swept (anchor (X a)) (Set.range (fun j => direction (X a) (X j)))

theorem row_generation {F : Type} {V : F → Submodule ℝ (Space d)}
    {U : F → Space d} {T : Set (Space d)} {h : ℕ} (X : Fin h → Space d) (a : Fin h)
    (base : EndLimit (rowTurns X a) V U) (added : AddedLimit T V U)
    (hs : rowTurns X a ⊆ closure (jumpDirections T))
    {f : F} (hf : maximalFamily V f) (hu : (U f)ᴴ * U f = 1)
    (hn : ∀ Y ∈ directions X a, U f * Y * (U f)ᴴ ∈ directions X a)
    (hv : V f ≤ directions X a) : V f = directions X a := by
  have hh : (anchor (X a)).IsHermitian := cfc_predicate Real.log _
  exact turns_generate hh base added hs hf hu hn hv

end LieMemory
