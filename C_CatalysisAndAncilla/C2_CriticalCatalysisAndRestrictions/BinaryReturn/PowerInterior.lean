import PowerScalar

noncomputable section
namespace FlagPowers
open Matrix QuantumFlags FlagSlopes FlagCompletion FlagAngles FlagMixture
open scoped ComplexOrder MatrixOrder Kronecker
set_option maxHeartbeats 1600000

variable {I O : Type} [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O]
  {X Y : Matrix I I ℂ} {U V G H : Matrix O O ℂ} {s d : ℝ} {χ : ℝ → ℝ}

omit [DecidableEq O] in
theorem mixture_trace (d : ℝ) (G U V : Matrix O O ℂ) :
    (G*blend d U V).trace.re =
      (1-d)*(G*U).trace.re + d*(G*V).trace.re := by
  simp only [blend,Matrix.mul_add,Matrix.mul_smul,trace_add,trace_smul,Complex.add_re,
    Complex.real_smul,Complex.re_ofReal_mul]

theorem cap {x y z : ℝ} (p : 0 < d) (q : d < 1)
    (l : 1 ≤ x + z) (e : (1-d)*x + d*y + z = 1) : y+z ≤ 1 := by
  by_contra! h
  nlinarith only [e,mul_le_mul_of_nonneg_left l (sub_nonneg.mpr q.le),mul_lt_mul_of_pos_left h p]

omit [DecidableEq I] in
theorem cross_pair (e : ¬ Nested X Y) : Exclusive X Y ∧ Exclusive Y X := by
  unfold Nested at e
  push Not at e
  exact e

theorem interior (hx : X.PosSemidef) (hy : Y.PosSemidef) (e : ¬ Nested X Y)
    (tx : X.trace = 1) (ty : Y.trace = 1)
    (hu : U.PosSemidef) (hv : V.PosSemidef) (tv : V.trace = 1)
    (n : Normal χ) (g : G.PosSemidef) (h : H.PosSemidef) (p : 0 < s) (q : s < 1)
    (hd : 0 < d) (hd' : d < 1)
    (bound : Bound X Y (U+V) V G H χ s 1)
    (m : 1 ≤ (G*U).trace.re + (H*V).trace.re)
    (eq : (G*blend d U V).trace.re + (H*V).trace.re = 1) : False := by
  obtain ⟨l,r⟩ := cross_pair e
  obtain ⟨θ,E,b⟩ := detect_exists hx l
  obtain ⟨η,F,c⟩ := detect_exists hy r
  have v : V ≤ U+V := le_add_of_nonneg_left hu.nonneg
  have a₀ := exclusive b hx hy tx ty (hu.add hv) hv hv tv v le_rfl
    hv tv zero_le_one (by rw [one_smul]; exact v) n g h p.le q bound
  have a₁ := exclusive c hy hx ty tx hv (hu.add hv) hv tv le_rfl v
    hv tv zero_le_one (by rw [one_smul]) n h g (sub_nonneg.mpr q.le)
      (sub_lt_self _ p) (flip p q bound)
  rw [ite_eq_right p.ne'] at a₀
  rw [ite_eq_right (sub_pos.mpr q).ne'] at a₁
  rw [mixture_trace] at eq
  have t := cap hd hd' m eq
  have u : (G*V).trace.re ≤ 0 := by
    apply (mul_le_mul_iff_right₀ b.pos).mp
    linarith only [a₀,t]
  have w : (H*V).trace.re ≤ 0 := by
    apply (mul_le_mul_iff_right₀ c.pos).mp
    linarith only [a₁,t]
  linarith only [a₀,w,mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr b.small.le) u]

theorem endpoint (hx : X.PosSemidef) (hy : Y.PosSemidef) (e : Exclusive X Y)
    (tx : X.trace = 1) (ty : Y.trace = 1)
    (hu : U.PosSemidef) (hv : V.PosSemidef) (tu : U.trace = 1) (tv : V.trace = 1)
    (n : Normal χ) (g : G.PosSemidef) (hd : 0 < d) (hd' : d < 1)
    (bound : Bound X Y (U+V) V G 0 χ 0 1) (m : 1 ≤ (G*U).trace.re)
    (eq : (G*blend d U V).trace.re = 1) :
    (U+V) * G * (U+V) = (U+V)*(U+V) := by
  obtain ⟨θ,E,b⟩ := detect_exists hx e
  have v : V ≤ U+V := le_add_of_nonneg_left hu.nonneg
  have a := exclusive b hx hy tx ty (hu.add hv) hv hv tv v le_rfl
    hv tv zero_le_one (by rw [one_smul]; exact v) n g PosSemidef.zero le_rfl zero_lt_one bound
  simp only [ite_true,zero_mul,trace_zero,Complex.zero_re] at a
  rw [mixture_trace] at eq
  have t := cap hd hd' (x := (G*U).trace.re) (y := (G*V).trace.re) (z := 0) (by rwa [add_zero]) (by rwa [add_zero])
  have z : (G*V).trace.re = 1 := by linarith only [a,t]
  have w : (G*U).trace.re = 1 := by
    apply (mul_right_injective₀ (sub_pos.mpr hd').ne')
    rw [z] at eq
    linarith only [eq]
  apply scalar_on_support (hu.add hv) g
  · rw [Matrix.mul_add,trace_add,Complex.add_re,z,w,trace_add,tu,tv,Complex.add_re,Complex.one_re]
  intro A ha ta c p f
  have k := exclusive b hx hy tx ty (hu.add hv) hv hv tv v le_rfl ha ta p f n g
    PosSemidef.zero le_rfl zero_lt_one bound
  simp only [ite_true,zero_mul,trace_zero,Complex.zero_re,z] at k
  apply (mul_le_mul_iff_right₀ b.pos).mp
  linarith only [k]

end FlagPowers
