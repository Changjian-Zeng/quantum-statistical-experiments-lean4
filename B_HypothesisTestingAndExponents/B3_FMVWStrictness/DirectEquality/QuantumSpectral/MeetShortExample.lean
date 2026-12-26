import QuantumSpectral.MeetShortMatrix

noncomputable section
namespace QuantumSpectral
open Set Matrix ZeroInterDuality
open scoped Matrix.Norms.Frobenius MatrixOrder ComplexOrder

variable {d m n : ℕ}


theorem short_bare (G : Space 4) :
    G ∈ bareRegion {shortP,shortQ} ↔ G.PosSemidef ∧ (G ≤ shortP ∨ G ≤ shortQ) := by
  apply short_bare_iff shortP_flat.1 shortQ_flat.1
    (shortA_compress shortP_flat.1 shortA_P).1
    (shortA_compress shortQ_flat.1 shortA_Q).1 shortCommon_leP
  intro Z p q
  rw [← shortJ_fix p q,← Matrix.mul_assoc,shortA_J]

theorem short_conjugate {A G D : Space d} (h : G ≤ D) : A*G*Aᴴ ≤ A*D*Aᴴ := by
  have e := (Matrix.le_iff.mp h).mul_mul_conjTranspose_same A
  rw [Matrix.mul_sub,Matrix.sub_mul] at e
  exact Matrix.le_iff.mpr e

theorem shortA_fixed {G : Space 4} (pg : G.PosSemidef) (j : shortJ * G=G) :
    shortA * G * shortAᴴ = G := by
  have u : shortA * G=G := by rw [← j,← Matrix.mul_assoc,shortA_J]
  have v := congrArg conjTranspose u
  rw [conjTranspose_mul,pg.isHermitian.eq] at v
  rw [u,v]

theorem short_endpoint {P : Space 4} (p : P.PosSemidef) (k : shortA*P=shortCommon)
    {a : ℝ} (h : Real.exp a • shortRho ≤ Real.exp (Real.log (33/16)) • P) : a ≤ 0 := by
  have tr := trace_mono PosSemidef.one (short_conjugate (A:=shortA) h)
  have f : shortJ * shortRho = shortRho := by rw [shortRho,Matrix.mul_smul,shortJ_idem]
  rw [Matrix.one_mul,Matrix.one_mul,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_smul,
    Matrix.smul_mul,shortA_fixed shortRho_flat.1 f,(shortA_compress p k).1,
    Real.exp_log (by norm_num),trace_smul,shortRho_flat.2,Complex.smul_re,smul_eq_mul,
    Complex.one_re,mul_one] at tr
  apply Real.exp_le_one_iff.mp
  exact tr.trans (by norm_num [shortCommon,shortJ,trace_smul,Matrix.trace,Fin.sum_univ_succ,
    Complex.real_smul])

theorem short_endpoint_P {a : ℝ}
    (h : Real.exp a • shortRho ≤ Real.exp (Real.log (33/16)) • shortP) : a ≤ 0 :=
  short_endpoint shortP_flat.1 shortA_P h

theorem short_endpoint_Q {a : ℝ}
    (h : Real.exp a • shortRho ≤ Real.exp (Real.log (33/16)) • shortQ) : a ≤ 0 :=
  short_endpoint shortQ_flat.1 shortA_Q h

theorem short_greatest {P : Space 4} (p : P.PosSemidef) (k : shortA*P=shortCommon)
    (l : shortCommon ≤ P) :
    IsGreatest {G : Space 4 | G.PosSemidef ∧ shortJ * G=G ∧ G ≤ P} shortCommon := by
  refine ⟨⟨shortCommon_psd,?_,l⟩,?_⟩
  · rw [shortCommon,Matrix.mul_smul,shortJ_idem]
  · rintro G ⟨pg,j,e⟩
    have m := short_conjugate (A:=shortA) e
    rwa [shortA_fixed pg j,(shortA_compress p k).1] at m

theorem short_same :
    IsGreatest {G : Space 4 | G.PosSemidef ∧ shortJ * G=G ∧ G ≤ shortP} shortCommon ∧
    IsGreatest {G : Space 4 | G.PosSemidef ∧ shortJ * G=G ∧ G ≤ shortQ} shortCommon :=
  ⟨short_greatest shortP_flat.1 shortA_P shortCommon_leP,
    short_greatest shortQ_flat.1 shortA_Q shortCommon_leQ⟩

end QuantumSpectral

#print axioms QuantumSpectral.short_bare
#print axioms QuantumSpectral.short_conjugate
#print axioms QuantumSpectral.shortA_fixed
#print axioms QuantumSpectral.short_endpoint
#print axioms QuantumSpectral.short_endpoint_P
#print axioms QuantumSpectral.short_endpoint_Q
#print axioms QuantumSpectral.short_greatest
#print axioms QuantumSpectral.short_same
