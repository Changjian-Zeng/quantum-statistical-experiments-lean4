import PatchMoment

noncomputable section
namespace FlagSplice
open Real Matrix QuantumFlags FlagSlopes Filter Topology
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
set_option maxHeartbeats 2200000
variable {I J O : Type} [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O] [Fintype J]
  {X Y : Matrix I I ℂ} {U V : Matrix O O ℂ} {n j : ℕ → ℕ} {x : ℝ} {f : ℝ → ℝ}


variable {m : J → ℕ} {s : ℝ → ℝ} {A B : Chart J O} {D : Chart J I} {r h : ℝ}

def Chart.tilted (A : Chart J O) (m : J → ℕ) (f : ℝ → ℝ) : Chart J O :=
  ⟨fun i t => exp ((m i:ℝ) * f t) • A.up i t,
   fun i t => exp (-(m i:ℝ) * f t) • A.down i t⟩

omit [Fintype O] [DecidableEq O] [Fintype J] in
theorem Chart.smooth.tilted (a : A.smooth) (m : J → ℕ) (hf : Continuous f) :
    (A.tilted m f).smooth := by
  intro i
  exact ⟨(continuous_const.mul hf).rexp.smul (a i).1,(continuous_const.mul hf).rexp.smul (a i).2⟩

omit [DecidableEq O] in
theorem frozen_tilt (A : Chart J O) (m : J → ℕ) (f : ℝ → ℝ) (i : J) (t : ℝ) :
    frozen f (m i) ((A.tilted m f).up i) ((A.tilted m f).down i) t =
      (A.up i t).trace.re - exp (-(m i:ℝ)*f t) * (A.down i t).trace.re := by
  simp only [frozen,Chart.tilted,trace_smul,Complex.real_smul,Complex.re_ofReal_mul]
  rw [← mul_assoc,← exp_add,neg_mul,neg_add_cancel,exp_zero,one_mul]

def Endpoint (f : ℝ → ℝ) (m : J → ℕ) (A : Chart J O) :=
  ∀ i, 0 < m i → ∀ t : ℝ, t = 0 ∨ t = 1 →
    (A.up i t).trace.re = exp (-(m i:ℝ)*f t) * (A.down i t).trace.re

omit [DecidableEq O] in
theorem ZeroMoment.equilibrium (p : ZeroMoment s h m A) (hh : 0 < h)
    (q : Endpoint (fun t => s t*h) m A) :
    Equilibrium (fun t => s t*h) m (A.tilted m (fun t => s t*h)) := by
  constructor
  · intro i hi
    rw [frozen_tilt,frozen_tilt,sub_eq_zero,sub_eq_zero]
    exact ⟨q i hi 0 (Or.inl rfl),q i hi 1 (Or.inr rfl)⟩
  intro t ht
  simp only [frozen_tilt]
  exact p.sum hh _ ht

omit [DecidableEq I] [Fintype I] in
theorem input_tilt (D : Chart J I) (m : J → ℕ) (f : ℝ → ℝ) (t : ℝ) :
    inputEffect (D.tilted m f) m f t = ∑ i, (D.up i t + D.down i t) := by
  simp only [inputEffect,Chart.tilted,smul_smul,← exp_add,neg_mul,neg_add_cancel,
    add_neg_cancel,exp_zero,one_smul]

def Common (X Y : Matrix I I ℂ) (D : Chart J I) (A B : Chart J O) :=
  ∀ i, ∀ t ∈ Set.Icc (0:ℝ) 1,
    Piece X Y (D.up i t) (A.up i t) (B.up i t) ∧
    Piece X Y (D.down i t) (A.down i t) (B.down i t)

omit [DecidableEq I] [DecidableEq O] [Fintype J] in
theorem Common.tilt (p : Common X Y D A B) (f : ℝ → ℝ) (h : ℝ) (m : J → ℕ) :
    SameMap X Y h m (D.tilted m f) (A.tilted m f) (B.tilted m (fun t => f t-h)) := by
  intro i t ht
  have a (u : ℝ) : exp (u*h) * exp (u*(f t-h)) = exp (u*f t) := by
    rw [← exp_add]
    congr 1
    ring
  simp only [Chart.tilted,smul_smul,a]
  exact ⟨(p i t ht).1.smul (exp_pos _).le,(p i t ht).2.smul (exp_pos _).le⟩

end FlagSplice
