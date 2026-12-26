import CenterZero

noncomputable section
namespace FlagSplice
open Real Matrix QuantumFlags FlagSlopes Filter Topology
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
set_option maxHeartbeats 2400000
variable {I O K : Type} [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O] [Fintype K]
  {X Y : Matrix I I ℂ} {U V : Matrix O O ℂ} {s : ℝ → ℝ} {r h : ℝ}


variable {m : K → ℕ} {A : Chart K O} {t d p q : ℝ} {T : Sector I O} {E : Matrix I I ℂ}

def Correctable (p q d : ℝ) (V L R : Matrix O O ℂ) :=
  0 ≤ d • V + increase p q L R ∧ 0 ≤ d • V + decrease p q L R

structure Partial (X Y : Matrix I I ℂ) (U V : Matrix O O ℂ) (T : Sector I O)
    (s : ℝ → ℝ) (h r d p q t : ℝ) : Prop where
  common : ∀ i,
    Piece X Y (T.D.up i t) (T.A.up i t) (T.B.up i t) ∧
    Piece X Y (T.D.down i t) (T.A.down i t) (T.B.down i t)
  cap : (r+r+r+d) • (1 : Matrix I I ℂ) ≤ 1 - ∑ i, (T.D.up i t + T.D.down i t)
  left : ScalarRow T.m T.A V (s t) h t
  right : ScalarRow T.m T.B V (s t-1) h t
  small : Correctable p q d V (mismatch T.m T.A U V s h t)
      (mismatch T.m T.B V V (fun x => s x-1) h t)

theorem Partial.adjoin (a : Partial X Y U V T s h r d p q t)
    (pr : Probe X Y E p q) (tx : X.trace = 1) (ty : Y.trace = 1)
    (hv : V.PosSemidef) (tv : V.trace = 1) :
    Piece X Y (d • (1 : Matrix I I ℂ))
      (replacement T.m T.A U V s h d t) (replacement T.m T.B V V (fun x => s x-1) h d t) := by
  have b := adjust pr tx ty hv tv (mismatch_trace tv) (mismatch_trace tv)
    (le_refl (d • (1 : Matrix I I ℂ))) a.small.1.posSemidef a.small.2.posSemidef
  rw [Matrix.mul_smul,Matrix.mul_smul,Matrix.mul_one,Matrix.mul_one,
    trace_smul,trace_smul,tx,ty,Complex.real_smul,mul_one,real_cast] at b
  exact b

theorem Partial.restore (a : Partial X Y U V T s h r d p q t)
    (pr : Probe X Y E p q) (tx : X.trace = 1) (ty : Y.trace = 1)
    (hv : V.PosSemidef) (tv : V.trace = 1) :
    Active X Y U V (T.restore U V s h d) (s t) h r t := by
  refine ⟨?_,?_,a.left.restore tv U d,
    ScalarRow.restore (s:=fun x => s x-1) a.right tv V d⟩
  · rintro (_|i)
    · exact ⟨a.adjoin pr tx ty hv tv,Piece.zero⟩
    exact a.common i
  change (r+r+r) • (1 : Matrix I I ℂ) ≤
    1 - ∑ i : Option T.J, ((T.D.adjoin (fun _ => d • (1:Matrix I I ℂ))).up i t +
      (T.D.adjoin (fun _ => d • (1:Matrix I I ℂ))).down i t)
  rw [Fintype.sum_option]
  simp only [Chart.adjoin,Option.elim_none,Option.elim_some,add_zero]
  have c := a.cap
  rw [add_smul,le_sub_iff_add_le,add_assoc] at c
  rw [le_sub_iff_add_le]
  exact c

end FlagSplice
