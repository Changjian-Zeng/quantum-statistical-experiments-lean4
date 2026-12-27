import StableSpace
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute

noncomputable section
namespace LieMemory
open Matrix BlockDiagMemory QuantumCommon
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator

variable {h d m n : ℕ} {X : Fin h → Space d}

theorem span_commutes {S : Set (Space d)} {Z : Space d}
    (h : ∀ x ∈ S, Commute x Z) {x : Space d} (hx : x ∈ Submodule.span ℝ S) : Commute x Z := by
  induction hx using Submodule.span_induction with
  | mem x hx => exact h x hx
  | zero => exact Commute.zero_left _
  | add x y _ _ a b => exact a.add_left b
  | smul r _ _ e => exact e.smul_left r

theorem commuting_hull {S : Set (Space d)} (h : ∀ x ∈ S, ∀ y ∈ S, Commute x y) :
    peak (hull S) = 0 := by
  let V := Submodule.span ℝ S
  have ab (x) (hx : x ∈ V) (y) (hy : y ∈ V) : Commute x y :=
    span_commutes (fun u hu => (span_commutes (fun v hv => h v hv u hu) hy).symm) hx
  have cl : ClosedUnderAction V := by
    intro x hx y hy
    change Complex.I • (x*y-y*x) ∈ V
    rw [(ab x hx y hy).eq,sub_self,smul_zero]
    exact V.zero_mem
  have sub : hull S ≤ V := fun _ hx => hx V cl Submodule.subset_span
  exact (peak_zero_iff _).mpr (fun x hx y hy => (ab x (sub hx) y (sub hy)).eq)

theorem commute_direction {P Q R : Space d} (a : Commute P R) (b : Commute Q R) :
    Commute (direction P Q) R := by
  have t := a.cfc_real (fun x : ℝ => x ^ (-(1:ℝ)/2))
  exact ((t.mul_left b).mul_left t).cfc_real Real.log

theorem commuting_exponent (hx : ∀ i j, Commute (X i) (X j)) (a : Fin h) :
    exponent X a = 0 := by
  have f (Z) (hz : Z ∈ generators X a) (i) : Commute Z (X i) := by
    rcases hz with rfl|⟨j,rfl⟩
    · exact (hx a i).cfc_real Real.log
    · exact commute_direction (hx a i) (hx j i)
  have g : ∀ Z ∈ generators X a, ∀ U ∈ generators X a, Commute Z U := by
    rintro Z hz U (rfl|⟨j,rfl⟩)
    · exact ((f Z hz a).symm.cfc_real Real.log).symm
    · exact (commute_direction (f Z hz a).symm (f Z hz j).symm).symm
  rw [exponent, commuting_hull g]

def IsDiagonal (X : Fin h → Space d) := ∀ i, ∀ u v, u ≠ v → X i u v = 0

theorem diagonal_commute (hx : IsDiagonal X) (i j : Fin h) : Commute (X i) (X j) := by
  have e (k : Fin h) : X k = diagonal (fun u => X k u u) := by
    ext u v
    by_cases h : u = v
    · subst v
      exact (diagonal_apply_eq _ _).symm
    · rw [diagonal_apply_ne _ h,hx k u v h]
  change X i * X j = X j * X i
  rw [e i,e j,diagonal_mul_diagonal,diagonal_mul_diagonal]
  congr 1
  funext u
  exact mul_comm _ _

theorem diagonal_word (hx : IsDiagonal X) (i : Fin h) {u v : Word d m} (h : u ≠ v) :
    copies X m i u v = 0 := by
  obtain ⟨j,hj⟩ : ∃ j, u j ≠ v j := by
    by_contra! e
    exact h (funext e)
  exact Finset.prod_eq_zero (Finset.mem_univ j) (hx i _ _ hj)

theorem invariant_entry (hx : IsDiagonal X) (i : Fin h) (z : Word d m) :
    Matrix.single z z (1 : ℂ) * copies X m i = copies X m i * Matrix.single z z 1 := by
  ext u v
  by_cases hu : u = z
  · subst u
    rw [single_mul_apply_same,one_mul]
    by_cases hv : v = z
    · subst v
      rw [mul_single_apply_same,mul_one]
    · rw [mul_single_apply_of_ne _ _ _ _ _ hv, diagonal_word hx i (Ne.symm hv)]
  · rw [single_mul_apply_of_ne _ _ _ _ _ hu]
    by_cases hv : v = z
    · subst v
      rw [mul_single_apply_same,diagonal_word hx i hu,zero_mul]
    · rw [mul_single_apply_of_ne _ _ _ _ _ hv]

def diagonal_blocks (hx : IsDiagonal X) (m : ℕ) : OrderedBlocks X m 0 1 where
  count := Fintype.card (Word d m)
  block j := let z := (Fintype.equivFin (Word d m)).symm j
             Matrix.single z z 1
  resolution := ((Fintype.equivFin (Word d m)).symm.sum_comp
    (fun z => Matrix.single z z (1 : ℂ))).trans sum_single_one
  adjoint _ := by rw [conjTranspose_single,star_one]
  idem _ := by rw [single_mul_single_same,one_mul]
  invariant i _ := invariant_entry hx i _
  indexed j := by
    let z := (Fintype.equivFin (Word d m)).symm j
    let r : Fin 0 → Fin (1 * (m+1)) := Fin.elim0
    refine ⟨Matrix.single z r 1,Matrix.single r z 1,?_⟩
    rw [single_mul_single_same,one_mul]

theorem diagonal_cost (hf : ∀ i, IsFaithfulState (X i)) (hx : IsDiagonal X)
    (a : Fin h) (aux : Bool) (le : m ≤ n) : exponent X a = 0 ∧ cost aux X n m = 1 := by
  have upper := ordered_upper aux hf le (show 0 < 1 by decide) (diagonal_blocks hx m)
  rw [pow_zero,pow_zero,one_mul] at upper
  exact ⟨commuting_exponent (diagonal_commute hx) a,
    Nat.le_antisymm upper (optimal aux hf le).1⟩

end LieMemory
