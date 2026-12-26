import ClosedSingle

noncomputable section
namespace ArcOrder
open Matrix QuantumCommon QCert BlockDiagMemory WordFixed
open CircleRead PeakForms SlopeForms TargetForms JointGrid CongruentForms
open scoped MatrixOrder ComplexOrder
set_option maxHeartbeats 320000

variable {L : Type}

def bareSingle (b : L) (X : Packet L) : Packet L := by
  classical
  exact ⟨X.D, fun l => if l = b then 1 else (X.val l ^ 2)⁻¹, fun l => by
    by_cases e : l = b
    · rw [ite_eq_left e]
      exact Matrix.PosDef.one
    rw [ite_eq_right e]
    exact (square_pd (X.hp l)).inv⟩

theorem bare_base (b : L) (X : Packet L) :
    (bareSingle b X).val b = (1 : Sq X.D) := by
  simp [bareSingle]

theorem bare_other (b : L) (X : Packet L) {l : L} (e : l ≠ b) :
    (bareSingle b X).val l = (X.val l ^ 2)⁻¹ := by
  simp [bareSingle,e]

variable [Fintype L]

theorem direct_congr (i : PhaseLabel L) (X Y : Packet L)
    (J : Matrix Y.D X.D ℂ) (K : Matrix X.D Y.D ℂ) (l : K * J = 1) (r : J * K = 1)
    (e : ∀ j, Y.val j = J * X.val j * Jᴴ) :
    directRead i Y = J * directRead i X * Jᴴ := by
  refine le_antisymm ?_ (direct_push i X Y J fun j => (e j).ge)
  have f (j) : K * Y.val j * Kᴴ ≤ X.val j := by
    rw [e, ← Matrix.mul_assoc, ← Matrix.mul_assoc, l, Matrix.one_mul,
      Matrix.mul_assoc, ← conjTranspose_mul, l, conjTranspose_one, Matrix.mul_one]
  have h := (Matrix.le_iff.mp (direct_push i Y X K f)).mul_mul_conjTranspose_same J
  rw [Matrix.mul_sub, Matrix.sub_mul, ← Matrix.mul_assoc J (K * directRead i Y),
    ← Matrix.mul_assoc J K, r, Matrix.one_mul, Matrix.mul_assoc (directRead i Y),
    ← conjTranspose_mul, r, conjTranspose_one, Matrix.mul_one] at h
  exact Matrix.le_iff.mpr h

def singleMatrix (b : L) (i : PhaseLabel L) (X : Packet L) : Sq X.D :=
  X.val b * (show Sq X.D from directRead i (bareSingle b X)) * X.val b

theorem single_direct (b : L) (X : Packet L) (i : PhaseLabel L) :
    partner i (minusInput b X) =
      X.val b * (show Sq X.D from directRead i (bareSingle b X)) * X.val b := by
  have u := (isUnit_iff_isUnit_det _).mp (X.hp b).isUnit
  have t := direct_congr i (bareSingle b X) (minusInput b X) (X.val b) (show Sq X.D from (X.val b)⁻¹)
    (nonsing_inv_mul _ u) (mul_nonsing_inv _ u) (by
      intro l
      change minusAt b X.val l = X.val b * (show Sq X.D from (bareSingle b X).val l) * (X.val b)ᴴ
      rw [(X.hp b).1.eq]
      by_cases e : l = b
      · rw [e, minus_base, bare_base, Matrix.mul_one, sq]
      rw [minus_other b X.val e, bare_other b X e])
  change directRead i (minusInput b X) =
    X.val b * (show Sq X.D from directRead i (bareSingle b X)) * (X.val b)ᴴ at t
  rw [(X.hp b).1.eq, direct_eq] at t
  exact t

variable {I O : Type} [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O]
    [DecidableEq L] {Z : Fin 2 → Sq I} {B : Fin 2 → Sq O}
    (hz : ∀ i, IsQuantumState (Z i)) (hy : ∀ i, IsQuantumState (B i))
    (u : Charts Z) (v : Charts B) [Nonempty u.F] [Nonempty v.F]

theorem single_actual {R : ℝ} (g : R ∈ blockSlopes (plainBlocks Z B))
    (a : L → Fin 2) (s : L → ℝ) (b : L) (i : PhaseLabel L) (t : s b < 0)
    (d : -1 < s b) (p : ∀ l, l ≠ b → 0 < s l) (h : ∀ l, l ≠ b → s l ≤ 1) :
    AtSlope R (singleMatrix b i) (singleOrder b s (freq i))
      (sample u hz a s) (sample v hy a s) := by
  have e := full_single_slope hz hy u v g a s b i t d p h
  unfold AtSlope traceValue at e
  rw [single_direct, single_direct] at e
  exact e

end ArcOrder
#print axioms ArcOrder.bareSingle
#print axioms ArcOrder.bare_base
#print axioms ArcOrder.bare_other
#print axioms ArcOrder.direct_congr
#print axioms ArcOrder.singleMatrix
#print axioms ArcOrder.single_direct
#print axioms ArcOrder.single_actual
