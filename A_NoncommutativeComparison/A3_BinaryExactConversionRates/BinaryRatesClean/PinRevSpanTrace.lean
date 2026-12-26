import PinRevSpanBase

noncomputable section
namespace PinRev
open Matrix QCert QuantumCommon BlockDiagMemory WordFixed Set
open scoped MatrixOrder ComplexOrder Matrix.Norms.Frobenius
set_option maxHeartbeats 1700000
variable {D G : Type} [Fintype D] [DecidableEq D] [Group G]
    {U : G → Sq D} {P Q H : Sq D}

omit [Group G] in
theorem average_positive (hp : P.PosSemidef) (h : H ∈ average U P) : H.PosSemidef := by
  have b : average U P ⊆ Ici 0 := by
    refine closure_minimal (convexHull_min ?_ (convex_Ici _)) isClosed_Ici
    rintro _ ⟨g,rfl⟩
    exact (hp.mul_mul_conjTranspose_same _).nonneg
  exact (show 0 ≤ H from b h).posSemidef

omit [Group G] in
theorem average_trace (h : H ∈ average U P) (A : Sq D) (t : ℝ)
    (b : ∀ g, (U g * P * (U g)ᴴ * A).trace.re ≤ t) : (H * A).trace.re ≤ t := by
  have s : average U P ⊆ {M : Sq D | (M * A).trace.re ≤ t} := by
    refine closure_minimal (convexHull_min ?_ ?_) (isClosed_le ?_ continuous_const)
    · rintro _ ⟨g,rfl⟩
      exact b g
    · intro X hx Y hy a d ha hd e
      change (X * A).trace.re ≤ t at hx
      change (Y * A).trace.re ≤ t at hy
      change ((a • X + d • Y) * A).trace.re ≤ t
      rw [Matrix.add_mul,Matrix.smul_mul,Matrix.smul_mul,Matrix.trace_add,Matrix.trace_smul,
        Matrix.trace_smul,Complex.add_re,Complex.real_smul,Complex.real_smul,Complex.re_ofReal_mul,
        Complex.re_ofReal_mul]
      exact (add_le_add (mul_le_mul_of_nonneg_left hx ha)
        (mul_le_mul_of_nonneg_left hy hd)).trans_eq (by rw [← add_mul,e,one_mul])
    exact Complex.continuous_re.comp (continuous_id.mul continuous_const).matrix_trace
  exact s h

theorem invariant_trace (r : Representation U) (h : H ∈ average U P)
    (a : ∀ g, Q * U g = U g * Q) : (H * Q).trace.re = (P * Q).trace.re := by
  have e (g : G) : (U g * P * (U g)ᴴ * Q).trace = (P * Q).trace := by
    rw [Matrix.trace_mul_cycle,← Matrix.mul_assoc,a,Matrix.mul_assoc (U g) Q P,
      Matrix.trace_mul_cycle,rep_iso r,Matrix.one_mul,Matrix.trace_mul_comm]
  apply le_antisymm (average_trace h Q _ (fun g => (congrArg Complex.re (e g)).le))
  have b := average_trace h (-Q) (-(P * Q).trace.re) (fun g => by
    rw [Matrix.mul_neg,Matrix.trace_neg,Complex.neg_re,e])
  rwa [Matrix.mul_neg,Matrix.trace_neg,Complex.neg_re,neg_le_neg_iff] at b

omit [Group G] in
theorem span_commutes (sp : P ∈ Submodule.span ℂ (Set.range U))
    (a : ∀ g, Q * U g = U g * Q) : Q * P = P * Q := by
  induction sp using Submodule.span_induction with
  | mem x h =>
    obtain ⟨g,rfl⟩ := h
    exact a g
  | zero => simp
  | add x y _ _ hx hy => rw [Matrix.mul_add,Matrix.add_mul,hx,hy]
  | smul c x _ hx => rw [Matrix.mul_smul,Matrix.smul_mul,hx]

theorem average_commutes (r : Representation U) (sp : P ∈ Submodule.span ℂ (Set.range U))
    (h : H ∈ average U P) (a : ∀ g, Q * U g = U g * Q) : H * Q = Q * H := by
  have s : average U P ⊆ {M : Sq D | M * Q = Q * M} := by
    refine closure_minimal (convexHull_min ?_ ?_) (isClosed_eq (by fun_prop) (by fun_prop))
    · rintro _ ⟨g,rfl⟩
      change U g * P * (U g)ᴴ * Q = Q * (U g * P * (U g)ᴴ)
      rw [← r.inv,← Matrix.mul_assoc Q,← Matrix.mul_assoc Q,a,Matrix.mul_assoc _ Q,
        span_commutes sp a,← Matrix.mul_assoc (U g) P,Matrix.mul_assoc _ Q,a,
        Matrix.mul_assoc]
    intro X hx Y hy b d _ _ _
    change X * Q = Q * X at hx
    change Y * Q = Q * Y at hy
    change (b • X + d • Y) * Q = Q * (b • X + d • Y)
    rw [Matrix.add_mul,Matrix.smul_mul,Matrix.smul_mul,hx,hy,Matrix.mul_add,
      Matrix.mul_smul,Matrix.mul_smul]
  exact s h

end PinRev
#print axioms PinRev.average_positive
#print axioms PinRev.average_trace
#print axioms PinRev.invariant_trace
#print axioms PinRev.span_commutes
#print axioms PinRev.average_commutes