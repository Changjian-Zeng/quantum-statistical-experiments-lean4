import ShiftJet

noncomputable section
namespace SlopeSufficiency
open Real Matrix QuantumFlags FlagSlopes FlagSplice FlagConstant FlagMixture FlagCompletion Filter Topology
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
set_option maxHeartbeats 2800000
variable {I O J : Type} [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O] [Fintype J]
  {X Y E : Matrix I I ℂ} {U V : Matrix O O ℂ} {s t h d r a b : ℝ}


variable {p q γ c : ℝ} {A B : Jet J O} {D : Jet J I}
  {z : J → ℝ} {m : J → ℕ} {u : ℝ → ℝ} {N : ℕ}

structure Boundary (A : Jet J O) (V : Matrix O O ℂ) (z : J → ℝ) (s t : ℝ) : Prop where
  pair : t = 0 ∨ t = 1 → ∀ i, (A.up i).trace.re = exp (-(s*z i)) * (A.down i).trace.re
  first : t = 0 → ∀ i, center V (A.up i) = 0
  last : t = 1 → ∀ i, center V (A.down i) = 0

omit [DecidableEq O] [Fintype J] in
theorem inner_boundary (A : Jet J O) (V : Matrix O O ℂ) (z : J → ℝ)
    (s : ℝ) (l : t ≠ 0) (r : t ≠ 1) : Boundary A V z s t :=
  ⟨fun e => (e.elim l r).elim,fun e => (l e).elim,fun e => (r e).elim⟩

omit [DecidableEq O] in
theorem Boundary.moment (b : Boundary A V z s t) (ht : t = 0 ∨ t = 1) :
    A.moment z s = 0 := by
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [b.pair ht i,factor_neg]
  ring

omit [DecidableEq O] in
theorem Boundary.balance (b : Boundary A V (realShift m h) (u t) t)
    (e : (N:ℝ)*h = c) (hc : 0 < c) (tv : V.trace = 1) (γ : ℝ) :
    ScalarRow (append m N) (A.balanced V (realShift m h) u c γ) V (u t) h t := by
  have z : center V V = 0 := by rw [center,tv,one_smul,sub_self]
  refine ⟨A.cancel m u e hc tv γ t,?_,?_,?_⟩
  · rintro (_|i) _ ht
    · simp only [Jet.balanced,Jet.extend,append,Option.elim_none,trace_smul,tv,
        Complex.real_smul,mul_one,Complex.ofReal_re,Jet.flow,b.moment ht,offset,
        zero_div,sub_zero,neg_mul]
      rw [show (N:ℝ)*(u t*h) = u t*c by rw [← e]; ring,mul_comm]
    change _ = exp (-(m i:ℝ)*(u t*h)) * (A.down i).trace.re
    rw [show -(m i:ℝ)*(u t*h) = -(u t * realShift m h i) by unfold realShift; ring]
    exact b.pair ht i
  · rintro ht (_|i) _
    · simp only [Jet.balanced,Jet.extend,Option.elim_none,center_mul,z,smul_zero]
    exact b.first ht i
  rintro ht (_|i) _
  · simp only [Jet.balanced,Jet.extend,Option.elim_none,center_mul,z,smul_zero]
  exact b.last ht i

def modify (D : Jet J I) (A B : Jet J O) (V : Matrix O O ℂ)
    (E : Matrix I I ℂ) (p q : ℝ) (u : ℝ → ℝ) (m : J → ℕ) (N : ℕ) (h c γ : ℝ) :
    Sector I O :=
  let z := realShift m h
  ⟨Option J,append m N,
    D.extend (fun x => response E p q (A.flow z (u x) c γ) (B.flow z (u x-1) c γ))
      (fun _ => γ • (1 : Matrix I I ℂ)),
    A.balanced V z u c γ,B.balanced V z (fun x => u x-1) c γ⟩

omit [Fintype I] [DecidableEq O] in
theorem modify_regular (D : Jet J I) (A B : Jet J O) (V : Matrix O O ℂ)
    (E : Matrix I I ℂ) (p q : ℝ) (hu : Continuous u) (m : J → ℕ) (N : ℕ)
    (h : ℝ) (hc : 0 < c) (γ : ℝ) (W : Set ℝ) :
    (modify D A B V E p q u m N h c γ).regular W :=
  ⟨D.extend_regular W (continuous_response E p q
    (A.flow_cont hu continuous_const hc γ)
    (B.flow_cont (hu.sub continuous_const) continuous_const hc γ)) continuous_const,
    A.balanced_regular _ _ hu hc _ _,
    B.balanced_regular _ _ (hu.sub continuous_const) hc _ _⟩

end SlopeSufficiency
