import PinRevSpanGap

noncomputable section
namespace PinRev
open Matrix QCert QuantumCommon BlockDiagMemory WordFixed Set
open scoped MatrixOrder ComplexOrder Matrix.Norms.Frobenius
set_option maxHeartbeats 1700000
variable {D G : Type} [Fintype D] [DecidableEq D] [Group G]
    {U : G → Sq D} {P Q H : Sq D}

theorem positive_product_trace (ph : P.PosSemidef) (qh : Q.PosSemidef) :
    0 ≤ (P * Q).trace.re := by
  have h := ph.conjTranspose_mul_mul_same (CFC.sqrt Q)
  have t := (Complex.nonneg_iff.mp h.trace_nonneg).1
  rw [Matrix.trace_mul_cycle,(CFC.sqrt_nonneg Q).posSemidef.isHermitian.eq,
    CFC.sqrt_mul_sqrt_self Q qh.nonneg,Matrix.trace_mul_comm] at t
  exact t

theorem trace_mono (le : Q ≤ H) (ph : P.PosSemidef) :
    (Q * P).trace.re ≤ (H * P).trace.re := by
  have h := positive_product_trace (Matrix.le_iff.mp le) ph
  rwa [Matrix.sub_mul,Matrix.trace_sub,Complex.sub_re,sub_nonneg] at h

theorem support_commute (hh : H.IsHermitian) (e : H * Q = Q * H) :
    binFlagProj H * Q = Q * binFlagProj H :=
  support_pull hh hh (m := 1) one_pos (by simpa using e)

theorem center_projection (r : Representation U)
    (ph : P.IsHermitian) (pi : P * P = P) (sp : P ∈ Submodule.span ℂ (Set.range U))
    (h : H ∈ average U P) (a : ∀ g, H * U g = U g * H) :
    binFlagProj H * P = P := by
  let Q := binFlagProj H
  have hh := (average_positive (atAngle_proj_pos ph pi) h).isHermitian
  have b : ∀ g, Q * U g = U g * Q := fun g => support_commute hh (a g)
  have c := span_commutes sp b
  have id : Q * Q = Q := arcOrbitProj_idem _
  have qh : Q.IsHermitian := arcOrbitProj_hermitian _
  have qh' : (1-Q).IsHermitian := by rw [Matrix.IsHermitian,conjTranspose_sub,conjTranspose_one,qh.eq]
  have id' : (1-Q) * (1-Q) = 1-Q := by rw [Matrix.sub_mul,Matrix.one_mul,Matrix.mul_sub,
    Matrix.mul_one,id,sub_self,sub_zero]
  have b' : ∀ g, (1-Q) * U g = U g * (1-Q) := by
    intro g
    rw [Matrix.sub_mul,Matrix.mul_sub,Matrix.one_mul,Matrix.mul_one,b]
  obtain ⟨j,k⟩ := product_projection ph pi qh' id'
    (by rw [Matrix.sub_mul,Matrix.mul_sub,Matrix.one_mul,Matrix.mul_one,c])
  have v := invariant_trace r h b'
  have fix : Q * H = H := binFlagProj_fix H
  rw [Matrix.trace_mul_comm,Matrix.sub_mul,Matrix.one_mul,fix,sub_self,Matrix.trace_zero,
    Complex.zero_re] at v
  have z : P * (1-Q) = 0 := by
    by_contra nz
    exact (positive_trace j k nz).ne v
  rw [Matrix.mul_sub,Matrix.mul_one,← c,sub_eq_zero] at z
  exact z.symm

theorem span_project {N : ℕ} (one : U 1 = 1) (mul : ∀ g h, U (g*h) = U g * U h)
    (inv : ∀ g, U g⁻¹ = (U g)ᴴ)
    (dim : ∀ x : D → ℂ, Module.finrank ℂ (Submodule.span ℂ (Set.range (fun g => U g *ᵥ x))) ≤ N)
    (ph : P.IsHermitian) (pi : P * P = P) (sp : P ∈ Submodule.span ℂ (Set.range U)) :
    ∃ Q : Sq D, Q.IsHermitian ∧ Q * Q = Q ∧ Q * P = P ∧
      (∀ g, Q * U g = U g * Q) ∧
      (∀ T : Sq D, (∀ g, T * U g = U g * T) → Q * T = T * Q) ∧
      ∀ (A : Sq D) (t : ℝ), A.PosSemidef →
        (∀ g, (U g * P * (U g)ᴴ * A).trace.re ≤ t) → (Q * A).trace.re ≤ N * t := by
  have r : Representation U := ⟨one,mul,inv⟩
  obtain ⟨H,h,a⟩ := average_center r P
  have hh := (average_positive (atAngle_proj_pos ph pi) h).isHermitian
  refine ⟨binFlagProj H,arcOrbitProj_hermitian _,arcOrbitProj_idem _,
    center_projection r ph pi sp h a,fun g => support_commute hh (a g),
    fun T ht => support_commute hh (average_commutes r sp h ht),?_⟩
  intro A t ha b
  apply (trace_mono (support_le r dim ph pi sp h a) ha).trans
  rw [Matrix.smul_mul,Matrix.trace_smul,Complex.real_smul,Complex.re_ofReal_mul]
  exact mul_le_mul_of_nonneg_left (average_trace h A t b) (Nat.cast_nonneg N)

end PinRev
#print axioms PinRev.positive_product_trace
#print axioms PinRev.trace_mono
#print axioms PinRev.support_commute
#print axioms PinRev.center_projection
#print axioms PinRev.span_project