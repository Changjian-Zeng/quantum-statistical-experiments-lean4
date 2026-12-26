import QuantumSpectral.StrongOpt
import QuantumSpectral.ReadoutOps
noncomputable section
namespace QuantumSpectral
open Matrix
open scoped MatrixOrder ComplexOrder
variable {m : ℕ}

open Set ZeroInterDuality
variable {S T : Set (Space m)} {n k : ℕ} {r p q s : ℝ}

theorem StrongFeasible.upper (h : StrongFeasible S T n r p) (hs : StateFamily S) : p ≤ 1 := by
  obtain ⟨f,hf,hp,_⟩ := h
  obtain ⟨Z,hz⟩ := hs.1
  exact (hp Z hz).trans (hf.bounds (hs.2 Z hz).1 (hs.2 Z hz).2).2

theorem StrongFeasible.le_best (h : StrongFeasible S T n r p) (hs : StateFamily S) :
    p ≤ bestSuccess S T n r := by
  exact le_csSup (show BddAbove {p | StrongFeasible S T n r p} from
    ⟨1,fun _ hh => StrongFeasible.upper hh hs⟩) h

theorem best_realized (hs : StateFamily S) (ht : StateFamily T) (n : ℕ) (r : ℝ) :
    StrongFeasible S T n r (bestSuccess S T n r) :=
  optimum_of_ceiling hs ht _ _ fun _ h => h.upper hs

theorem feasible_constant (hs : StateFamily S) (ht : StateFamily T) (n : ℕ) (r : ℝ) :
    StrongFeasible S T n r (min 1 (Real.exp (-(n:ℝ)*r))) := by
  have he : 0 < Real.exp (-(n:ℝ)*r) := Real.exp_pos _
  refine ⟨_,(readout_one m n).scale (c := min 1 (Real.exp (-(n:ℝ)*r)))
    ⟨le_min zero_le_one he.le,min_le_left _ _⟩,?_,?_⟩
  · intro Z hz
    simp [(hs.2 Z hz).2]
  · intro Z hz
    simpa only [(ht.2 Z hz).2, Complex.one_re,one_pow,mul_one] using
      min_le_right (1 : ℝ) (Real.exp (-(n:ℝ)*r))

theorem best_bounds (hs : StateFamily S) (ht : StateFamily T) (n : ℕ) (r : ℝ) :
    bestSuccess S T n r ∈ Ioc (0:ℝ) 1 :=
  ⟨lt_of_lt_of_le (lt_min zero_lt_one (Real.exp_pos _))
    ((feasible_constant hs ht n r).le_best hs), (best_realized hs ht n r).upper hs⟩

theorem best_restrict {U V : Set (Space m)} (hs : StateFamily S) (ht : StateFamily T)
    (hu : StateFamily U) (hU : U ⊆ S) (hV : V ⊆ T) (n : ℕ) (he : s ≤ r) :
    bestSuccess S T n r ≤ bestSuccess U V n s :=
  ((best_realized hs ht n r).restrict hU hV he).le_best hu

theorem best_shift (hs : StateFamily S) (ht : StateFamily T) (n : ℕ) (he : r ≤ s) :
    Real.exp (-(n:ℝ)*(s-r)) * bestSuccess S T n r ≤ bestSuccess S T n s := by
  obtain ⟨f,hf,hp,hb⟩ := best_realized hs ht n r
  have hc : Real.exp (-(n:ℝ)*(s-r)) ∈ Icc (0:ℝ) 1 := by
    exact ⟨(Real.exp_pos _).le,Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (by simp) (sub_nonneg.mpr he))⟩
  apply StrongFeasible.le_best _ hs
  refine ⟨_,hf.scale hc,fun Z hz => mul_le_mul_of_nonneg_left (hp Z hz) hc.1,?_⟩
  intro Z hz
  apply (mul_le_mul_of_nonneg_left (hb Z hz) hc.1).trans
  rw [← Real.exp_add,show -(n:ℝ)*(s-r) + -n*r = -n*s by ring]

theorem best_join (hs : StateFamily S) (ht : StateFamily T) (n k : ℕ)
    (e : (n:ℝ)*r + k*s = ((n+k:ℕ):ℝ)*q) :
    bestSuccess S T n r * bestSuccess S T k s ≤ bestSuccess S T (n+k) q := by
  obtain ⟨f,hf,hp,hb⟩ := best_realized hs ht n r
  obtain ⟨g,hg,hq,hc⟩ := best_realized hs ht k s
  apply StrongFeasible.le_best _ hs
  refine ⟨_,hf.mul hg,fun Z hz => mul_le_mul (hp Z hz) (hq Z hz)
    (best_bounds hs ht k s).1.le (hf.nonneg (hs.2 Z hz).1),?_⟩
  intro Z hz
  apply (mul_le_mul (hb Z hz) (hc Z hz) (hg.nonneg (ht.2 Z hz).1) (Real.exp_pos _).le).trans
  rw [← Real.exp_add,neg_mul,neg_mul,← neg_add,e,neg_mul]

end QuantumSpectral
