import ExponentRead

noncomputable section
namespace AngleExponent
open Matrix QuantumFlags FlagSlopes FlagCompletion FlagAngles FlagMixture FlagPowers Real
open scoped ComplexOrder MatrixOrder Kronecker
set_option maxHeartbeats 1750000

variable {I O : Type} [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O]
  {X Y : Matrix I I ℂ} {S T U V G H : Matrix O O ℂ} {s P β c b : ℝ}

theorem test_bound (hx : X.PosSemidef) (hy : Y.PosSemidef)
    (tx : X.trace = 1) (ty : Y.trace = 1)
    (hu : U.PosSemidef) (hv : V.PosSemidef) (tu : U.trace = 1) (tv : V.trace = 1)
    (a : U ≤ S) (d : V ≤ S) (e : V ≤ T) (g : G.PosSemidef) (h : H.PosSemidef)
    (p : 0 ≤ s) (q : s < 1) (bound : Bound X Y S T G H (character (some β)) s P)
    (hc : 0 < c) (hc' : c ≤ 1) (hb : 0 < b) (hb' : b ≤ 1) (t : ℝ) :
    c ^ β * P ≤ b ^ β * (if s = 0 then (1-c^2)*(G*U).trace.re else 0) +
      (if s = 0 then c^2*(G*V).trace.re else
        exp (s*t)*(c^2*(G*V).trace.re) + exp ((s-1)*t)*(H*V).trace.re) := by
  let R := (I × Bool) × (Bool × O)
  let K := reset (1-test I) (ray north ⊗ₖ U)
  let L := reset (test I) (ray north ⊗ₖ V)
  let M : R ⊕ R → Matrix (Bool × O) (I × Bool) ℂ := Sum.elim K L
  have hu' : (ray north ⊗ₖ U).PosSemidef := (posSemidef_vecMulVec_self_star _).kronecker hu
  have hv' : (ray north ⊗ₖ V).PosSemidef := (posSemidef_vecMulVec_self_star _).kronecker hv
  have tu' : (ray north ⊗ₖ U).trace = 1 := by rw [trace_kronecker,ray_trace north_unit,tu,one_mul]
  have tv' : (ray north ⊗ₖ V).trace = 1 := by rw [trace_kronecker,ray_trace north_unit,tv,one_mul]
  have tp : ∑ z, (M z)ᴴ * M z = 1 := by
    simp only [M,K,L,R,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,
      reset_gram (test_rest I) hu' tu',reset_gram (test_pos I) hv' tv',sub_add_cancel]
  have u := south_unit (d := (c:ℂ)) (by rw [Complex.norm_real,Real.norm_of_nonneg hc.le]; exact hc')
  have v := south_unit (d := (b:ℂ)) (by rw [Complex.norm_real,Real.norm_of_nonneg hb.le]; exact hb')
  have a₀ : applyFamily K (X ⊗ₖ ray (south c)) = (1-c^2) • (ray north ⊗ₖ U) :=
    reset_on_test (test_rest I) hu (by
      rw [Matrix.mul_sub,Matrix.mul_one,trace_sub,trace_kronecker,tx,ray_trace u,one_mul,
        test_probability tx,Complex.ofReal_sub,Complex.ofReal_one])
  have a₁ : applyFamily K (Y ⊗ₖ ray north) = (0:ℝ) • (ray (south b) ⊗ₖ V) := by
    have j := reset_on_test (test_rest I) hu (X := Y) (x := north) (c := 0) (by
      rw [Matrix.mul_sub,Matrix.mul_one,trace_sub,trace_kronecker,ty,ray_trace north_unit,one_mul,
        north_probability ty,sub_self,Complex.ofReal_zero])
    rw [zero_smul] at j ⊢
    exact j
  have b₀ : applyFamily L (X ⊗ₖ ray (south c)) = c^2 • (ray north ⊗ₖ V) :=
    reset_on_test (test_pos I) hv (test_probability tx c)
  have b₁ : applyFamily L (Y ⊗ₖ ray north) = (1:ℝ) • (ray north ⊗ₖ V) :=
    reset_on_test (test_pos I) hv (by rw [north_probability ty,Complex.ofReal_one])
  let w : R ⊕ R → Bool → ℂ := Sum.elim (fun _ => south b) (fun _ => north)
  have i₀ (i : R ⊕ R) : lands S north (branch X (south c) (M i)) := by
    cases i with
    | inl j => exact image_range hx a₀ north_unit hu (by nlinarith) a j
    | inr j => exact image_range hx b₀ north_unit hv (by nlinarith) d j
  have i₁ (i : R ⊕ R) : lands T (w i) (branch Y north (M i)) := by
    cases i with
    | inl j => exact image_range hy a₁ v hv zero_le_one e j
    | inr j => exact image_range hy b₁ north_unit hv le_rfl e j
  have z : ‖rayInner (south c) north‖ = c := by
    rw [inner_swap,norm_star,FlagPowers.pair,Complex.norm_real,Real.norm_of_nonneg hc.le]
  have m : ‖rayInner north (south b)‖ = b := by
    rw [FlagPowers.pair,Complex.norm_real,Real.norm_of_nonneg hb.le]
  have m' : ‖rayInner north north‖ = 1 := by rw [north_unit,norm_one]
  have l := bound (R ⊕ R) (south c) north (fun _ => north) w M u north_unit
    (norm_pos_iff.mp (z.symm ▸ hc)) (z.trans_le hc')
    (by rw [z]; exact Real.rpow_pos_of_pos hc _)
    (fun _ => north_unit) (by rintro (_|_); exact v; exact north_unit)
    (by rintro (_|_); exact norm_pos_iff.mp (m.symm ▸ hb); exact norm_pos_iff.mp (m'.symm ▸ one_pos))
    (by rintro (_|_); exact m.trans_le hb'; exact m'.le) tp i₀ i₁
  simp only [z,Fintype.sum_sum_type,M,w,Sum.elim_inl,Sum.elim_inr,m,m',character,Real.one_rpow,
    one_mul,← Finset.mul_sum] at l
  refine l.trans (add_le_add (le_of_eq (congrArg (fun t => b ^ β * t)
    (success_sum (s := s) hy h a₀ a₁ v G))) ?_)
  by_cases eq : s = 0
  · simp only [eq,ite_true,FlagPowers.score]
    exact (measured_sum b₀ north_unit G).le
  rw [ite_eq_right eq]
  exact failure_sum hx hy g h p q t b₀ b₁

end AngleExponent
