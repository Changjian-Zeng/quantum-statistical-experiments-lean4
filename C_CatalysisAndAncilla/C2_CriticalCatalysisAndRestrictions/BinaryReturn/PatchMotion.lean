import FlagSplice

noncomputable section
namespace FlagSplice
open Real Matrix QuantumFlags FlagSlopes Filter Topology
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
set_option maxHeartbeats 2200000
variable {I J O : Type} [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O] [Fintype J]
  {X Y : Matrix I I ℂ} {U V : Matrix O O ℂ} {n j : ℕ → ℕ} {x : ℝ} {f : ℝ → ℝ}


structure Chart (J O : Type) where
  up : J → ℝ → Matrix O O ℂ
  down : J → ℝ → Matrix O O ℂ

def Chart.sample (A : Chart J O) (n : ℕ) : Column J O :=
  ⟨fun i k => A.up i (parameter n k),fun i k => A.down i (parameter n k)⟩

def Chart.smooth (A : Chart J O) := ∀ i, Continuous (A.up i) ∧ Continuous (A.down i)

theorem Sample.move (s : Sample n j x) (r : ℕ) :
    Sample n (fun k => j k-r) x :=
  ⟨s.large,(s.shift_ratio r).2,fun k => (Nat.sub_le _ _).trans (s.bound k),s.interval⟩

theorem Sample.here (s : Sample n j x) :
    Tendsto (fun k => parameter (n k) (j k)) atTop (𝓝 (position x)) := by
  simpa using s.plus 0

def frozen (f : ℝ → ℝ) (m : ℕ) (P Q : ℝ → Matrix O O ℂ) (t : ℝ) :=
  exp (-(m:ℝ) * f t) * (P t).trace.re - (Q t).trace.re

def localFlow (f : ℝ → ℝ) (m r : ℕ) (P Q : ℝ → Matrix O O ℂ) (n j : ℕ) :=
  prior f n j r * (ahead f n (j-r) m * (P (parameter n (j-r+m))).trace.re -
    (Q (parameter n (j-r))).trace.re)

omit [DecidableEq O] in
theorem Sample.local_limit (s : Sample n j x) (hf : Continuous f)
    (m r : ℕ) {P Q : ℝ → Matrix O O ℂ} (p : Continuous P) (q : Continuous Q) :
    Tendsto (fun k => localFlow f m r P Q (n k) (j k)) atTop
      (𝓝 (exp ((r:ℝ)*f (position x)) * frozen f m P Q (position x))) := by
  have a : Continuous (fun t => (P t).trace.re) := by unfold trace; fun_prop
  have b : Continuous (fun t => (Q t).trace.re) := by unfold trace; fun_prop
  exact (s.prior_limit hf r).mul ((((s.move r).ahead_limit hf m).mul
    (a.continuousAt.tendsto.comp ((s.move r).plus m))).sub
      (b.continuousAt.tendsto.comp (s.minus r)))

def crossFlow (f : ℝ → ℝ) (m r : ℕ) (P Q : ℝ → Matrix O O ℂ) (n j : ℕ) :=
  if r ≤ j ∧ j-r+m ≤ n then localFlow f m r P Q n j else 0

omit [DecidableEq O] in
theorem Sample.cross_limit (s : Sample n j x) (hf : Continuous f)
    (m r : ℕ) (hr : r < m) {P Q : ℝ → Matrix O O ℂ} (p : Continuous P) (q : Continuous Q)
    (l : frozen f m P Q 0 = 0) (u : frozen f m P Q 1 = 0) :
    Tendsto (fun k => crossFlow f m r P Q (n k) (j k)) atTop
      (𝓝 (exp ((r:ℝ)*f (position x)) * frozen f m P Q (position x))) := by
  have z := s.local_limit hf m r p q
  by_cases e : x = 0 ∨ x = 1
  · have t : frozen f m P Q (position x) = 0 := by
      rcases e with e|e
      · rw [e,position_left (by norm_num),l]
      rw [e,position_right (by norm_num),u]
    rw [t,mul_zero] at z ⊢
    rw [Metric.tendsto_nhds] at z ⊢
    intro ε he
    filter_upwards [z ε he] with k g
    unfold crossFlow
    split
    · exact g
    simpa using he
  push Not at e
  apply z.congr'
  filter_upwards [s.inside m e.1 e.2] with k a
  simp [crossFlow,show r ≤ j k by omega,show j k-r+m ≤ n k by omega]

end FlagSplice
