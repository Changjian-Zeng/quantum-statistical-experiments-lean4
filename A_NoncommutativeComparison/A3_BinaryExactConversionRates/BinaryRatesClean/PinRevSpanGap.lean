import PinRevSpanOrbit
import PinRevSpanTrace

noncomputable section
namespace PinRev
open Matrix QCert QuantumCommon BlockDiagMemory WordFixed Set
open scoped MatrixOrder ComplexOrder Matrix.Norms.Frobenius
set_option maxHeartbeats 1700000
variable {D G : Type} [Fintype D] [DecidableEq D] [Group G]
    {U : G → Sq D} {P Q H : Sq D}

variable {N : ℕ}

theorem positive_trace (ph : P.IsHermitian) (pi : P * P = P) (pn : P ≠ 0) :
    0 < P.trace.re := zero_lt_one.trans_le (nonzero_size ph pi pn)

omit [DecidableEq D] in
theorem product_projection (ph : P.IsHermitian) (pi : P * P = P)
    (qh : Q.IsHermitian) (qi : Q * Q = Q) (a : Q * P = P * Q) :
    (P * Q).IsHermitian ∧ P * Q * (P * Q) = P * Q := by
  constructor
  · rw [Matrix.IsHermitian,conjTranspose_mul,ph.eq,qh.eq,a]
  rw [← Matrix.mul_assoc,Matrix.mul_assoc P Q P,a,← Matrix.mul_assoc,pi,Matrix.mul_assoc,qi]

theorem gap_bound (r : Representation U)
    (dim : ∀ x, Module.finrank ℂ (cyclic U x) ≤ N)
    (ph : P.IsHermitian) (pi : P * P = P) (sp : P ∈ Submodule.span ℂ (Set.range U))
    (h : H ∈ average U P) (a : ∀ g, H * U g = U g * H)
    {t : ℝ} (ht : 0 < t) {x : D → ℂ} (nx : x ≠ 0) (hx : H *ᵥ x = (t:ℂ) • x) :
    1 ≤ (N:ℝ) * t := by
  let R := arcOrbitProj (cyclic U x)
  have rh : R.IsHermitian := arcOrbitProj_hermitian _
  have ri : R * R = R := arcOrbitProj_idem _
  have rn : R ≠ 0 := by
    intro z
    have e : R *ᵥ x = x := arcOrbitProj_fix (cyclic_mem r x)
    rw [z,Matrix.zero_mulVec] at e
    exact nx e.symm
  have b : ∀ g, R * U g = U g * R := cyclic_commute r x
  have e : H * R = (t:ℂ) • R := cyclic_eigen a hx
  have eq : t * R.trace.re = (P * R).trace.re := by
    have q := invariant_trace r h b
    rwa [e,Matrix.trace_smul,smul_eq_mul,Complex.re_ofReal_mul] at q
  have pn : P * R ≠ 0 := by
    intro z
    rw [z,Matrix.trace_zero,Complex.zero_re] at eq
    exact (mul_pos ht (positive_trace rh ri rn)).ne' eq
  obtain ⟨p,i⟩ := product_projection ph pi rh ri (span_commutes sp b)
  have s := nonzero_size p i pn
  rw [← eq] at s
  rw [mul_comm]
  exact s.trans (mul_le_mul_of_nonneg_left ((cyclic_size U x).trans
    (Nat.cast_le.mpr (dim x))) ht.le)

theorem support_le (r : Representation U)
    (dim : ∀ x, Module.finrank ℂ (cyclic U x) ≤ N)
    (ph : P.IsHermitian) (pi : P * P = P) (sp : P ∈ Submodule.span ℂ (Set.range U))
    (h : H ∈ average U P) (a : ∀ g, H * U g = U g * H) :
    binFlagProj H ≤ (N:ℝ) • H := by
  have hp := average_positive (atAngle_proj_pos ph pi) h
  obtain ⟨J,fj,v,E,m⟩ := atAngle_spectrum hp
  have gap (j : J) : 1 ≤ (N:ℝ) * v j := by
    obtain ⟨i,ne⟩ : ∃ i, E j *ᵥ Pi.single i 1 ≠ 0 := by
      by_contra! z
      exact m.ne j (Matrix.ext_of_mulVec_single (fun i => by rw [z,Matrix.zero_mulVec]))
    apply gap_bound r dim ph pi sp h a (m.pos j) ne
    rw [Matrix.mulVec_mulVec,m.eig,Matrix.smul_mulVec]
  rw [← spectrum_support m]
  have e : H = ∑ j, v j • E j := by simpa only [Complex.coe_smul] using m.expand.symm
  rw [e,Finset.smul_sum,Matrix.le_iff,← Finset.sum_sub_distrib]
  apply Matrix.posSemidef_sum
  intro j _
  rw [smul_smul]
  have p := (atAngle_proj_pos (m.herm j) (m.idem j)).smul (sub_nonneg.mpr (gap j))
  rwa [sub_smul,one_smul] at p

end PinRev
#print axioms PinRev.positive_trace
#print axioms PinRev.product_projection
#print axioms PinRev.gap_bound
#print axioms PinRev.support_le