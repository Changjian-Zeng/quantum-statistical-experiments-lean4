import FlagCover

noncomputable section
namespace FlagSplice
open Real Matrix QuantumFlags FlagSlopes Filter Topology
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
set_option maxHeartbeats 2400000
variable {I O K : Type} [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O] [Fintype K]
  {X Y : Matrix I I ℂ} {U V : Matrix O O ℂ} {s : ℝ → ℝ} {r h : ℝ}


def extra (m : K → ℕ) : Option K → ℕ := fun i => i.elim 0 m

def Chart.adjoin (A : Chart K O) (C : ℝ → Matrix O O ℂ) : Chart (Option K) O :=
  ⟨fun i t => i.elim (C t) (fun j => A.up j t),fun i t => i.elim 0 (fun j => A.down j t)⟩

def mismatch (m : K → ℕ) (A : Chart K O) (U V : Matrix O O ℂ) (s : ℝ → ℝ) (h t : ℝ) :=
  center V U - center V (rowImage m A (s t) h t)

def replacement (m : K → ℕ) (A : Chart K O) (U V : Matrix O O ℂ) (s : ℝ → ℝ) (h d t : ℝ) :=
  mismatch m A U V s h t + d • V

def Sector.restore (T : Sector I O) (U V : Matrix O O ℂ) (s : ℝ → ℝ) (h d : ℝ) : Sector I O :=
  ⟨Option T.J,extra T.m,T.D.adjoin (fun _ => d • (1 : Matrix I I ℂ)),
    T.A.adjoin (replacement T.m T.A U V s h d),
    T.B.adjoin (replacement T.m T.B V V (fun t => s t-1) h d)⟩

structure ScalarRow (m : K → ℕ) (A : Chart K O) (V : Matrix O O ℂ) (s h t : ℝ) : Prop where
  moment : rowMoment m A s h t = 0
  balance : ∀ i, 0 < m i → t = 0 ∨ t = 1 →
    (A.up i t).trace.re = exp (-(m i:ℝ)*(s*h)) * (A.down i t).trace.re
  lower : t = 0 → ∀ i, 0 < m i → center V (A.up i t) = 0
  upper : t = 1 → ∀ i, 0 < m i → center V (A.down i t) = 0

variable {m : K → ℕ} {A : Chart K O} {t d : ℝ}

omit [DecidableEq O] in
theorem mismatch_trace (tv : V.trace = 1) :
    (mismatch m A U V s h t).trace = 0 := by
  rw [mismatch,trace_sub,trace_center tv,trace_center tv,sub_zero]

omit [DecidableEq O] in
theorem replacement_center (tv : V.trace = 1) :
    center V (replacement m A U V s h d t) = mismatch m A U V s h t := by
  have z : center V V = 0 := by rw [center,tv,one_smul,sub_self]
  rw [replacement,center_add,center_mul,z,smul_zero,add_zero,center,mismatch_trace tv,
    zero_smul,sub_zero]

omit [DecidableEq O] in
theorem ScalarRow.restore (a : ScalarRow m A V (s t) h t) (tv : V.trace = 1)
    (U : Matrix O O ℂ) (d : ℝ) :
    RowAt (extra m) (A.adjoin (replacement m A U V s h d)) U V (s t) h t := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · rw [rowMoment,Fintype.sum_option]
    have e : factor (s t) 0 = 0 := by simp [factor]
    simpa [Chart.adjoin,extra,e,rowMoment] using a.moment
  · rw [rowImage,Fintype.sum_option]
    simp only [extra,Chart.adjoin,Option.elim_none,Option.elim_some,Nat.cast_zero,
      zero_mul,neg_zero,exp_zero,one_smul,add_zero]
    rw [center_add,replacement_center tv]
    unfold mismatch rowImage
    abel
  · rintro (_|i) hi
    · simp [extra] at hi
    exact a.balance i hi
  · rintro e (_|i) hi
    · simp [extra] at hi
    exact a.lower e i hi
  rintro e (_|i) hi
  · simp [extra] at hi
  exact a.upper e i hi

end FlagSplice
