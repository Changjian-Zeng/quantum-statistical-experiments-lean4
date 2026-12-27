import FcbJoint.WordAlgebra
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.Log.Basic

noncomputable section
namespace JointOrdered

open Matrix NormedSpace
open scoped ComplexOrder

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

open scoped Matrix.Norms.Operator in
theorem pair_exp (x : Matrix ι ι ℂ × Matrix κ κ ℂ) :
    exp x = (exp x.1, exp x.2) :=
  Prod.ext (Prod.fst_exp x) (Prod.snd_exp x)

open scoped Matrix.Norms.L2Operator

theorem half_factor {C : Matrix ι ι ℂ} (hc : C.IsHermitian) :
    (exp ((1 / 2 : ℝ) • C))ᴴ * exp ((1 / 2 : ℝ) • C) = exp C := by
  have hh := hc.smul (show IsSelfAdjoint (1 / 2 : ℝ) from star_trivial _)
  rw [hh.exp.eq, ← Matrix.exp_add_of_commute _ _ (Commute.refl _), ← add_smul, add_halves, one_smul]

theorem faithful_square {C : Matrix ι ι ℂ} (hc : C.IsHermitian)
    (x : Matrix ι ι ℂ) :
    0 ≤ (exp C * (xᴴ * x)).trace ∧ ((exp C * (xᴴ * x)).trace = 0 ↔ x = 0) := by
  let b := exp ((1 / 2 : ℝ) • C)
  have hb : bᴴ = b := (hc.smul (show IsSelfAdjoint (1 / 2 : ℝ) from star_trivial _)).exp.eq
  have hbb : bᴴ * b = exp C := half_factor hc
  have eq : (exp C * (xᴴ * x)).trace = ((x * b)ᴴ * (x * b)).trace := by
    rw [← hbb, conjTranspose_mul, hb, Matrix.mul_assoc, trace_mul_comm b]
    simp only [Matrix.mul_assoc]
  rw [eq, trace_conjTranspose_mul_self_eq_zero_iff]
  refine ⟨(posSemidef_conjTranspose_mul_self _).trace_nonneg, ?_⟩
  have hu : IsUnit b := Matrix.isUnit_exp _
  exact ⟨fun hx => hu.mul_right_cancel (hx.trans (zero_mul b).symm),
    fun hx => by rw [hx, zero_mul]⟩

theorem trace_exp_pos [Nonempty ι] {C x : Matrix ι ι ℂ}
    (hc : C.IsHermitian) (hx : x.IsHermitian) : 0 < (exp C * exp x).trace := by
  rw [← half_factor hx]
  obtain ⟨p, z⟩ := faithful_square hc (exp ((1 / 2 : ℝ) • x))
  exact lt_of_le_of_ne p (Ne.symm (mt z.mp (Matrix.isUnit_exp _).ne_zero))

theorem equal_from_logs {a b : ℂ} (ha : 0 < a) (hb : 0 < b)
    (h : Real.log a.re = Real.log b.re) : a = b := by
  obtain ⟨ra, ia⟩ := Complex.pos_iff.mp ha
  obtain ⟨rb, ib⟩ := Complex.pos_iff.mp hb
  exact Complex.ext (Real.log_injOn_pos ra rb h) (ia.symm.trans ib)

abbrev Pair (ι κ : Type*) := Matrix ι ι ℂ × Matrix κ κ ℂ

def difference (C : Pair ι κ) : Pair ι κ →L[ℂ] ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x => (exp C.1 * x.1).trace - (exp C.2 * x.2).trace
      map_add' := by
        intro x y
        simp only [Prod.fst_add, Prod.snd_add, Matrix.mul_add, trace_add]
        ring
      map_smul' := by
        intro c x
        simp only [Prod.smul_fst, Prod.smul_snd, Matrix.mul_smul, trace_smul,
          RingHom.id_apply, smul_sub] }


variable (W : Submodule ℝ (Pair ι κ)) (C : Pair ι κ)

def JointSelf : Prop := ∀ x : W, x.val.1.IsHermitian ∧ x.val.2.IsHermitian

def CommonLogs (U : Set W) : Prop :=
  ∀ x ∈ U, Real.log (exp C.1 * exp x.val.1).trace.re =
    Real.log (exp C.2 * exp x.val.2).trace.re

def SameTrace (a : Pair ι κ) : Prop :=
  (exp C.1 * a.1).trace = (exp C.2 * a.2).trace

omit [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] in
theorem joint_self (hs : JointSelf W) (x : W) : IsSelfAdjoint (x : Pair ι κ) :=
  Prod.ext (hs x).1.eq (hs x).2.eq

theorem both_sides (hc : C.1.IsHermitian ∧ C.2.IsHermitian)
    (eq : ∀ a ∈ StarAlgebra.adjoin ℂ (W : Set (Pair ι κ)), SameTrace C a)
    (a : Pair ι κ) (ha : a ∈ StarAlgebra.adjoin ℂ (W : Set (Pair ι κ))) :
    a.1 = 0 ↔ a.2 = 0 := by
  have e := eq (star a * a) (mul_mem (star_mem ha) ha)
  change (exp C.1 * (a.1ᴴ * a.1)).trace = (exp C.2 * (a.2ᴴ * a.2)).trace at e
  rw [← (faithful_square hc.1 a.1).2, ← (faithful_square hc.2 a.2).2, e]

variable [Nonempty ι] [Nonempty κ] {U : Set W}

theorem common_exp_zero (hc : C.1.IsHermitian ∧ C.2.IsHermitian) (hs : JointSelf W)
    (hl : CommonLogs W C U) (x : W) (hx : x ∈ U) :
    difference C (exp (x : Pair ι κ)) = 0 := by
  change (exp C.1 * (exp (x : Pair ι κ)).1).trace -
    (exp C.2 * (exp (x : Pair ι κ)).2).trace = 0
  rw [pair_exp, sub_eq_zero]
  exact equal_from_logs (trace_exp_pos hc.1 (hs x).1) (trace_exp_pos hc.2 (hs x).2) (hl x hx)

theorem joint_words (hc : C.1.IsHermitian ∧ C.2.IsHermitian) (hs : JointSelf W)
    (br : ClosedBrackets W) (hu : IsOpen U) (hne : U.Nonempty) (hl : CommonLogs W C U)
    (l : List W) : SameTrace C (word W l) := by
  have h := continue_exp W (difference C) hu hne (common_exp_zero W C hc hs hl)
  exact sub_eq_zero.mp (ordered_zero W (difference C) br (exp_moments W (difference C) h) l)

theorem joint_trace (hc : C.1.IsHermitian ∧ C.2.IsHermitian) (hs : JointSelf W)
    (br : ClosedBrackets W) (hu : IsOpen U) (hne : U.Nonempty) (hl : CommonLogs W C U)
    (a : Pair ι κ) (ha : a ∈ StarAlgebra.adjoin ℂ (W : Set (Pair ι κ))) : SameTrace C a :=
  sub_eq_zero.mp (open_to_star W (difference C) (joint_self W hs) br hu hne
    (common_exp_zero W C hc hs hl) a ha)

theorem joint_support (hc : C.1.IsHermitian ∧ C.2.IsHermitian) (hs : JointSelf W)
    (br : ClosedBrackets W) (hu : IsOpen U) (hne : U.Nonempty) (hl : CommonLogs W C U)
    (a : Pair ι κ) (ha : a ∈ StarAlgebra.adjoin ℂ (W : Set (Pair ι κ))) :
    a.1 = 0 ↔ a.2 = 0 :=
  both_sides W C hc (joint_trace W C hc hs br hu hne hl) a ha


omit [Nonempty ι] [Nonempty κ] in
theorem translated_logs (central : ∀ x : W, Commute C (x : Pair ι κ))
    (hl : ∀ x ∈ U, Real.log (exp (C.1 + x.val.1)).trace.re =
      Real.log (exp (C.2 + x.val.2)).trace.re) : CommonLogs W C U := by
  intro x hx
  have h₁ : Commute C.1 x.val.1 := congrArg Prod.fst (central x).eq
  have h₂ : Commute C.2 x.val.2 := congrArg Prod.snd (central x).eq
  rw [← Matrix.exp_add_of_commute _ _ h₁, ← Matrix.exp_add_of_commute _ _ h₂]
  exact hl x hx

theorem projection_trace (hc : C.1.IsHermitian ∧ C.2.IsHermitian) (hs : JointSelf W)
    (br : ClosedBrackets W) (hu : IsOpen U) (hne : U.Nonempty) (hl : CommonLogs W C U)
    (p : Pair ι κ) (hp : p ∈ StarAlgebra.adjoin ℂ (W : Set (Pair ι κ)))
    (proj : star p * p = p) (nz : p ≠ 0) :
    (exp C.1 * p.1).trace = (exp C.2 * p.2).trace ∧ 0 < (exp C.1 * p.1).trace := by
  refine ⟨joint_trace W C hc hs br hu hne hl p hp, ?_⟩
  have ne : p.1 ≠ 0 := fun h => nz (Prod.ext h ((joint_support W C hc hs br hu hne hl p hp).mp h))
  have e : p.1ᴴ * p.1 = p.1 := congrArg Prod.fst proj
  have pos := faithful_square hc.1 p.1
  rw [e] at pos
  exact lt_of_le_of_ne pos.1 (Ne.symm (mt pos.2.mp ne))

end JointOrdered