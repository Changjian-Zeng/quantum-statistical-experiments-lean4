import ShiftControl

noncomputable section
namespace SlopeSufficiency
open Real Matrix QuantumFlags FlagSlopes FlagSplice FlagConstant FlagMixture FlagCompletion Filter Topology
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
set_option maxHeartbeats 2800000
variable {I O J : Type} [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O] [Fintype J]
  {X Y E : Matrix I I ℂ} {U V : Matrix O O ℂ} {s t h d r a b : ℝ}


variable {p q γ c : ℝ}

structure Jet (J O : Type) where
  up : J → Matrix O O ℂ
  down : J → Matrix O O ℂ

def Jet.moment (A : Jet J O) (z : J → ℝ) (s : ℝ) :=
  ∑ i, (factor s (z i) * (A.up i).trace.re + factor s (-z i) * (A.down i).trace.re)

def Jet.output (A : Jet J O) (z : J → ℝ) (s : ℝ) :=
  ∑ i, (exp (s*z i) • A.up i + exp (-(s*z i)) • A.down i)

def Jet.total (A : Jet J O) := ∑ i, (A.up i + A.down i)

def Jet.flow (A : Jet J O) (z : J → ℝ) (s c γ : ℝ) := offset s c γ (A.moment z s)

def realShift (m : J → ℕ) (h : ℝ) (i : J) := (m i:ℝ)*h

def append (m : J → ℕ) (N : ℕ) (i : Option J) := i.elim N m

def Jet.extend (A : Jet J O) (F G : ℝ → Matrix O O ℂ) : Chart (Option J) O :=
  ⟨fun i t => i.elim (F t) A.up,fun i t => i.elim (G t) A.down⟩

def Jet.balanced (A : Jet J O) (V : Matrix O O ℂ) (z : J → ℝ) (s : ℝ → ℝ) (c γ : ℝ) :=
  A.extend (fun t => A.flow z (s t) c γ • V) (fun _ => γ • V)

variable {A B : Jet J O} {D : Jet J I}

omit [DecidableEq O] in
theorem Jet.moment_cont {Z : Type} [TopologicalSpace Z] {u : Z → ℝ} {v : Z → J → ℝ}
    (A : Jet J O) (a : Continuous u) (b : Continuous v) :
    Continuous (fun t => A.moment (v t) (u t)) := by
  unfold moment
  apply continuous_finsetSum
  intro i _
  have e := (continuous_apply i).comp b
  exact ((factor_continuous a e).mul continuous_const).add
    ((factor_continuous a e.neg).mul continuous_const)

omit [Fintype O] [DecidableEq O] in
theorem Jet.output_cont {Z : Type} [TopologicalSpace Z] {u : Z → ℝ} {v : Z → J → ℝ}
    (A : Jet J O) (a : Continuous u) (b : Continuous v) :
    Continuous (fun t => A.output (v t) (u t)) := by
  unfold output
  apply continuous_finsetSum
  intro i _
  have e := a.mul ((continuous_apply i).comp b)
  exact (e.rexp.smul continuous_const).add (e.neg.rexp.smul continuous_const)

omit [DecidableEq O] in
theorem Jet.flow_cont {Z : Type} [TopologicalSpace Z] {u : Z → ℝ} {v : Z → J → ℝ}
    (A : Jet J O) (a : Continuous u) (b : Continuous v) (hc : 0 < c) (γ : ℝ) :
    Continuous (fun t => A.flow (v t) (u t) c γ) :=
  offset_continuous a (A.moment_cont a b) γ hc

omit [Fintype O] [DecidableEq O] [Fintype J] in
theorem Jet.extend_regular {F G : ℝ → Matrix O O ℂ} (A : Jet J O) (W : Set ℝ)
    (a : Continuous F) (b : Continuous G) :
    (A.extend F G).regular W := by
  rintro (_|i)
  · exact ⟨a.continuousOn,b.continuousOn⟩
  exact ⟨continuousOn_const,continuousOn_const⟩

omit [DecidableEq O] in
theorem Jet.balanced_regular {u : ℝ → ℝ} (A : Jet J O) (V : Matrix O O ℂ)
    (z : J → ℝ) (a : Continuous u) (hc : 0 < c) (γ : ℝ) (W : Set ℝ) :
    (A.balanced V z u c γ).regular W :=
  A.extend_regular W ((A.flow_cont a (continuous_const (y:=z)) hc γ).smul continuous_const)
    continuous_const

omit [DecidableEq O] in
theorem Jet.cancel (A : Jet J O) (m : J → ℕ) (u : ℝ → ℝ)
    {N : ℕ} (e : (N:ℝ)*h = c) (hc : 0 < c) (tv : V.trace = 1) (γ t : ℝ) :
    rowMoment (append m N) (A.balanced V (realShift m h) u c γ) (u t) h t = 0 := by
  rw [rowMoment,Fintype.sum_option]
  simp only [balanced,extend,append,Option.elim_none,Option.elim_some,neg_mul,e,
    trace_smul,tv,Complex.real_smul,mul_one,Complex.ofReal_re]
  exact offset_cancel _ _ _ hc

omit [DecidableEq O] in
theorem Jet.center (A : Jet J O) (V : Matrix O O ℂ) (m : J → ℕ) (u : ℝ → ℝ)
    (N : ℕ) (tv : V.trace = 1) (γ t h c : ℝ) :
    FlagSplice.center V (rowImage (append m N) (A.balanced V (realShift m h) u c γ) (u t) h t) =
      FlagSplice.center V (A.output (realShift m h) (u t)) := by
  have z : FlagSplice.center V V = 0 := by rw [FlagSplice.center,tv,one_smul,sub_self]
  rw [rowImage,Fintype.sum_option,center_add]
  simp only [balanced,extend,append,Option.elim_none,Option.elim_some,
    center_add,center_mul,z,smul_zero,add_zero,zero_add]
  congr 1
  unfold output
  exact Finset.sum_congr rfl fun i _ => by
    rw [realShift,neg_mul,show (m i:ℝ)*(u t*h) = u t*(m i*h) by ring]

end SlopeSufficiency
