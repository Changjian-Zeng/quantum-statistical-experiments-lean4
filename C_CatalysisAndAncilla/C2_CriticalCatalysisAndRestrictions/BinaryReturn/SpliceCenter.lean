import SplicePhysical

noncomputable section
namespace FlagSplice
open Real Matrix QuantumFlags FlagSlopes
open scoped ComplexOrder MatrixOrder
set_option maxHeartbeats 2000000

variable {I J O : Type} [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O]
  [Fintype J] [DecidableEq J]
  {X Y E F : Matrix I I ℂ} {U V B C : Matrix O O ℂ}


def center (V A : Matrix O O ℂ) : Matrix O O ℂ := A - A.trace • V

omit [DecidableEq O] in
theorem trace_center (t : V.trace = 1) : (center V U).trace = 0 := by
  simp [center,Matrix.trace_smul,t]

def incoming (w : J → ℝ) (A : J → J → Matrix O O ℂ) (k : J) :=
  ∑ j, w j • A j k

def deficit (w : J → ℝ) (A : J → J → Matrix O O ℂ) (T V : Matrix O O ℂ) (k : J) :=
  center V T - (w k)⁻¹ • center V (incoming w A k)

omit [DecidableEq O] [DecidableEq J] in
theorem trace_deficit (t : V.trace = 1) (w : J → ℝ) (A : J → J → Matrix O O ℂ) (k : J) :
    (deficit w A U V k).trace = 0 := by
  rw [deficit,trace_sub,Matrix.trace_smul,trace_center t,trace_center t,smul_zero,sub_zero]

def emission (Z : Matrix I I ℂ) (D : J → J → Matrix I I ℂ) (k : J) :=
  (Z * (∑ j, D k j)).trace

def Balanced (Z : Matrix I I ℂ) (w : J → ℝ) (D : J → J → Matrix I I ℂ)
    (A : J → J → Matrix O O ℂ) :=
  ∀ k, (incoming w A k).trace = w k * emission Z D k

omit [DecidableEq O] [DecidableEq J] in
theorem fill_eq {T : Matrix O O ℂ} (t : T.trace = 1) (z : X.trace = 1)
    {w : J → ℝ} (pw : ∀ j, 0 < w j) {A : J → J → Matrix O O ℂ}
    {D : J → J → Matrix I I ℂ} (b : Balanced X w D A)
    (k : J) :
    incoming w A k + w k • (deficit w A T V k +
      (X * (1 - ∑ j, D k j)).trace • V) = w k • T := by
  rw [deficit,smul_add,smul_sub,smul_inv_smul₀ (pw k).ne',center,center,t,
    one_smul,b k,emission,Matrix.mul_sub,Matrix.mul_one,trace_sub,z,sub_smul,one_smul,
    mul_smul,smul_sub,smul_sub]
  have e (A : Matrix O O ℂ) : (w k : ℂ) • A = w k • A := by
    ext i j
    simp [Complex.real_smul]
  rw [e]
  abel

def join (A : J → J → Matrix O O ℂ) (M : J → Matrix O O ℂ) (j k : J) :=
  A j k + if j = k then M j else 0

omit [DecidableEq O] [Fintype O] in
theorem incoming_join (w : J → ℝ) (A : J → J → Matrix O O ℂ) (M : J → Matrix O O ℂ) (k : J) :
    incoming w (join A M) k = incoming w A k + w k • M k := by
  simp [incoming,join,smul_add,smul_ite,Finset.sum_add_distrib]

omit [DecidableEq O] in
/-- Trace currents and traceless defects can be corrected separately. -/
theorem apply_deficit {D : J → J → Matrix I I ℂ} {A B : J → J → Matrix O O ℂ}
    {a b : J → ℝ} (p : ∀ j k, Piece X Y (D j k) (A j k) (B j k))
    (ha : ∀ j, 0 < a j) (hb : ∀ j, 0 < b j) [Nonempty J]
    (tx : X.trace = 1) (ty : Y.trace = 1) (tu : U.trace = 1) (tv : V.trace = 1)
    (bx : Balanced X a D A) (by' : Balanced Y b D B)
    (r : ∀ k, let G := 1 - ∑ j, D k j
      Piece X Y G (deficit a A U V k + (X * G).trace • V)
        (deficit b B V V k + (Y * G).trace • V)) :
    HasClassicalReturn X Y U V := by
  let G := fun k => 1 - ∑ j, D k j
  let M := fun k => deficit a A U V k + (X * G k).trace • V
  let N := fun k => deficit b B V V k + (Y * G k).trace • V
  apply Piece.table (D:=join D G) (A:=join A M) (B:=join B N) (a:=a) (b:=b)
  · intro j k
    unfold join
    apply (p j k).add
    by_cases e : j = k
    · simpa only [e,ite_true,eq_self] using r j
    simp only [e,ite_false]
    exact Piece.zero
  · exact ha
  · exact hb
  · exact Finset.sum_pos (fun j _ => ha j) Finset.univ_nonempty
  · exact Finset.sum_pos (fun j _ => hb j) Finset.univ_nonempty
  · intro j
    simp [join,Finset.sum_add_distrib,G]
  · intro k
    rw [← incoming,incoming_join]
    exact fill_eq tu tx ha bx k
  · intro k
    rw [← incoming,incoming_join]
    exact fill_eq tv ty hb by' k

end FlagSplice
