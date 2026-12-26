import PowerRestriction

noncomputable section
namespace FlagPowers
open Matrix QuantumFlags FlagSlopes FlagCompletion FlagAngles FlagMixture
open scoped ComplexOrder MatrixOrder Kronecker
set_option maxHeartbeats 1550000

variable {I O : Type} [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O]
  {X Y : Matrix I I ℂ} {U V G : Matrix O O ℂ}
  {P : ℝ} {β : Option ℝ}

theorem boundary_case (hx : X.PosSemidef) (hy : Y.PosSemidef)
    (hu : U.PosSemidef) (hv : V.PosSemidef) (tv : V.trace = 1)
    (g : G.PosSemidef) (n : BoundaryTest X Y U V β)
    (b : Limited X Y (U+V) V G 0 (character β) 0 P) (u : P ≤ (G*V).trace.re) :
    P ≤ (G*U).trace.re := by
  by_contra! w
  obtain ⟨d,hd,hd',a,c⟩ := choose_mixture (Complex.nonneg_iff.mp (trace_product g hu)).1
    (z := 0) le_rfl (by simpa using w) (y := (G*V).trace.re) (by simpa using u)
  rw [add_zero,← mixture_trace] at a c
  let t := (G*blend d U V).trace.re⁻¹
  have t₀ : 0 < t := inv_pos.mpr a
  have t₁ : 1 < t*P := by
    unfold t
    rw [lt_inv_mul_iff₀ a,mul_one]
    exact c
  have f := rescale hx hy g PosSemidef.zero (s := 0) zero_lt_one t₀.le b
  rw [smul_zero] at f
  have e : (t • G * blend d U V).trace.re = 1 := by
    rw [scalar_trace]
    exact inv_mul_cancel₀ a.ne'
  have p : Limited X Y (U+V) V (t • G) 0 (character β) 0 1 := by
    intro R fr card x y v w K l m z i j xh yh ne q tp k r
    exact (mul_le_mul_of_nonneg_left t₁.le j.le).trans
      (f R card x y v w K l m z i j xh yh ne q tp k r)
  have s := n d hd hd' _ (g.smul t₀.le) e p
  have q := congrArg Complex.re (scalar_expectation hu hv s)
  rw [scalar_trace,tv,Complex.one_re] at q
  exact t₁.not_ge ((mul_le_mul_of_nonneg_left u t₀.le).trans_eq q)

theorem comparison_of_no_witness (hx : X.PosSemidef) (hy : Y.PosSemidef)
    (e : Exclusive X Y) (tx : X.trace = 1) (ty : Y.trace = 1)
    (hu : U.PosSemidef) (hv : V.PosSemidef) (tv : V.trace = 1)
    (n : NoWitness X Y U V) : Comparison X Y U V := by
  intro β s P G H g h p q b
  rcases p.eq_or_lt with z|z
  · subst s
    have r := zero_right b
    have u := upper_reset hx hy e tx ty hu hv tv (character_normal β) g PosSemidef.zero
      le_rfl zero_lt_one r
    simp only [zero_mul,trace_zero,Complex.zero_re,add_zero] at u
    exact (boundary_case hx hy hu hv tv g (fun d a b => (n d a b β).2) r u).trans
      (le_add_of_nonneg_right (Complex.nonneg_iff.mp (trace_product h hv)).1)
  exact strict_case hx hy hu hv g h z q
    (fun d a b G H => (n d a b β).1 s G H z q) b
    (upper_reset hx hy e tx ty hu hv tv (character_normal β) g h z.le q b)

theorem weak_iff (hx : X.PosSemidef) (hy : Y.PosSemidef) (e : ¬ Nested X Y)
    (tx : X.trace = 1) (ty : Y.trace = 1)
    (hu : U.PosSemidef) (hv : V.PosSemidef) (tu : U.trace = 1) (tv : V.trace = 1) :
    NoWitness X Y U V ↔ Comparison X Y U V :=
  ⟨comparison_of_no_witness hx hy (cross_pair e).1 tx ty hu hv tv,
    no_witness hx hy e tx ty hu hv tu tv⟩

theorem admissible_iff (hx : X.PosSemidef) (hy : Y.PosSemidef) (e : ¬ Nested X Y)
    (tx : X.trace = 1) (ty : Y.trace = 1)
    (hu : U.PosSemidef) (hv : V.PosSemidef) (tu : U.trace = 1) (tv : V.trace = 1) :
    AdmissibleTests X Y U V ↔ AdmissibleComparison X Y U V := by
  have a := (cross_pair e).1
  constructor
  · intro n β s P G H g h p q w b
    rcases p.eq_or_lt with z|z
    · subst s
      have r := zero_right b
      have u := upper_reset hx hy a tx ty hu hv tv (character_normal β) g PosSemidef.zero
        le_rfl zero_lt_one r
      simp only [zero_mul,trace_zero,Complex.zero_re,add_zero] at u
      exact (boundary_case hx hy hu hv tv g (n.2 β w) r u).trans
        (le_add_of_nonneg_right (Complex.nonneg_iff.mp (trace_product h hv)).1)
    exact strict_case hx hy hu hv g h z q (n.1 s β z q w) b
      (upper_reset hx hy a tx ty hu hv tv (character_normal β) g h z.le q b)
  intro f
  constructor
  · intro s β p q w d hd hd' G H g h eq b
    exact interior hx hy e tx ty hu hv tv (character_normal β) g h p q hd hd'
      ((limited_iff hx hy (hu.add hv) hv g h q).mp b)
      (f β s 1 G H g h p.le q w b) eq
  intro β w d hd hd' G g eq b
  have k := f β 0 1 G 0 g PosSemidef.zero le_rfl zero_lt_one w b
  simp only [zero_mul,trace_zero,Complex.zero_re,add_zero] at k
  exact endpoint hx hy a tx ty hu hv tu tv (character_normal β) g hd hd'
    ((limited_iff hx hy (hu.add hv) hv g PosSemidef.zero zero_lt_one).mp b) k eq

theorem admissible_of_return (hx : X.PosSemidef) (hy : Y.PosSemidef) (e : ¬ Nested X Y)
    (tx : X.trace = 1) (ty : Y.trace = 1)
    (hu : U.PosSemidef) (hv : V.PosSemidef) (tu : U.trace = 1) (tv : V.trace = 1)
    (f : Extended (Pure X Y) U V) : AdmissibleTests X Y U V ∧ AdmissibleComparison X Y U V := by
  have k := comparison_of_return hx hy e tx ty hu hv tu tv f
  have t : AdmissibleComparison X Y U V :=
    fun β s P G H g h p q _ => k β s P G H g h p q
  exact ⟨(admissible_iff hx hy e tx ty hu hv tu tv).mpr t,t⟩

end FlagPowers
