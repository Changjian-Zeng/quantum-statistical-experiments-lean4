import QuantumSpectral.PositiveOpt

noncomputable section
namespace QuantumSpectral.Positive
open Matrix
open scoped MatrixOrder ComplexOrder
variable {m : ℕ}

open Set ZeroInterDuality
variable {S T : Set (Space m)} {n k : ℕ} {r p q s : ℝ}

theorem best_realized (hs : StateFamily S) (ht : PositiveFamily T) (n : ℕ) (r : ℝ) :
    StrongFeasible S T n r (bestSuccess S T n r) :=
  optimum_of_ceiling hs ht _ _ fun _ h => h.upper hs


theorem feasible_positive (hs : StateFamily S) (ht : PositiveFamily T) (n : ℕ) (r : ℝ) :
    ∃ p : ℝ, 0 < p ∧ StrongFeasible S T n r p := by
  let u := fun Y : Space m => Y.trace.re ^ n
  have cu : Continuous u := by unfold u; fun_prop
  obtain ⟨b,hb⟩ := (ht.compact.image cu).bddAbove
  let M := max 1 b
  have hm : 1 ≤ M := le_max_left _ _
  have mp : 0 < M := zero_lt_one.trans_le hm
  let e := Real.exp (-(n:ℝ)*r)
  let c := min 1 (e / M)
  have hp : 0 < c := lt_min zero_lt_one (div_pos (Real.exp_pos _) mp)
  refine ⟨c,hp,_,(readout_one m n).scale (c := c) ⟨hp.le,min_le_left _ _⟩,?_,?_⟩
  · intro Z hz
    simp only [(hs.2 Z hz).2,Complex.one_re,one_pow,mul_one,le_refl]
  · intro Y hy
    have bd : u Y ≤ M := le_trans (hb ⟨Y,hy,rfl⟩) (le_max_right _ _)
    exact (mul_le_mul_of_nonneg_left bd hp.le).trans
      ((le_div_iff₀ mp).mp (min_le_right 1 (e/M)))

theorem best_bounds (hs : StateFamily S) (ht : PositiveFamily T) (n : ℕ) (r : ℝ) :
    bestSuccess S T n r ∈ Ioc (0:ℝ) 1 := by
  obtain ⟨p,hp,h⟩ := feasible_positive hs ht n r
  exact ⟨hp.trans_le (h.le_best hs),(best_realized hs ht n r).upper hs⟩

theorem best_restrict {U V : Set (Space m)} (hs : StateFamily S) (ht : PositiveFamily T)
    (hu : StateFamily U) (hU : U ⊆ S) (hV : V ⊆ T) (n : ℕ) (he : s ≤ r) :
    bestSuccess S T n r ≤ bestSuccess U V n s :=
  ((best_realized hs ht n r).restrict hU hV he).le_best hu

theorem best_shift (hs : StateFamily S) (ht : PositiveFamily T) (n : ℕ) (he : r ≤ s) :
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

theorem best_join (hs : StateFamily S) (ht : PositiveFamily T) (n k : ℕ)
    (e : (n:ℝ)*r + k*s = ((n+k:ℕ):ℝ)*q) :
    bestSuccess S T n r * bestSuccess S T k s ≤ bestSuccess S T (n+k) q := by
  obtain ⟨f,hf,hp,hb⟩ := best_realized hs ht n r
  obtain ⟨g,hg,hq,hc⟩ := best_realized hs ht k s
  apply StrongFeasible.le_best _ hs
  refine ⟨_,hf.mul hg,fun Z hz => mul_le_mul (hp Z hz) (hq Z hz)
    (best_bounds hs ht k s).1.le (hf.nonneg (hs.2 Z hz).1),?_⟩
  intro Z hz
  apply (mul_le_mul (hb Z hz) (hc Z hz) (hg.nonneg (ht.pos Z hz)) (Real.exp_pos _).le).trans
  rw [← Real.exp_add,neg_mul,neg_mul,← neg_add,e,neg_mul]

end QuantumSpectral.Positive
