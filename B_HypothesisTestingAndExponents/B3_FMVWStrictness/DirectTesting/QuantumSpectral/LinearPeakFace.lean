import QuantumSpectral.LinearPeakFidelity

/-! Rigidity of the maximizing trace at fixed phase. No nonsingularity is required. -/
noncomputable section
namespace QuantumSpectral
open Matrix
open scoped MatrixOrder ComplexOrder
variable {m : ℕ} {ρ σ X Y : Space m}

private theorem peak_sq_eq (h : sq Y ≤ sq X) (e : sq X ≤ (Xᴴ*Y).trace.re) : X = Y := by
  have sym : (Yᴴ*X).trace.re = (Xᴴ*Y).trace.re := by
    rw [← Complex.conj_re (Xᴴ * Y).trace, ← Complex.star_def, ← trace_conjTranspose,
      conjTranspose_mul, conjTranspose_conjTranspose]
  apply sub_eq_zero.mp
  apply eq_zero_of_sq
  refine le_antisymm ?_ (Complex.nonneg_iff.mp
    (posSemidef_conjTranspose_mul_self (X-Y)).trace_nonneg).1
  unfold sq at h e ⊢
  simp only [conjTranspose_sub,Matrix.sub_mul,Matrix.mul_sub,trace_sub,Complex.sub_re,sym]
  linarith only [h,e]

/-- A square Gram upper bound exposes its positive square root under the real trace. -/
theorem gram_trace_face {A B : Space m} (h : A*Aᴴ ≤ B)
    (e : (CFC.sqrt B).trace.re ≤ A.trace.re) :
    A = CFC.sqrt B ∧ A.PosSemidef ∧ A*Aᴴ = B := by
  have hb : B.PosSemidef := (le_trans (posSemidef_self_mul_conjTranspose A).nonneg h).posSemidef
  let S := CFC.sqrt B
  let R := CFC.sqrt S
  have ps : S.PosSemidef := (CFC.sqrt_nonneg B).posSemidef
  have hs : Sᴴ = S := ps.isHermitian
  have eqs : S*Sᴴ = B := by rw [hs,CFC.sqrt_mul_sqrt_self _ hb.nonneg]
  have hr : Rᴴ = R := (CFC.sqrt_nonneg S).posSemidef.isHermitian
  have eqr : R*R = S := CFC.sqrt_mul_sqrt_self _ ps.nonneg
  obtain ⟨C,hc,ec⟩ := (gram_factor A S).mp (h.trans_eq eqs.symm)
  have k : R = R*C := by
    apply peak_sq_eq
    · have l := sq_le_of_gram ((gram_factor (R*C) R).mpr ⟨C,hc,rfl⟩)
      change sq (R*C) ≤ (Rᴴ*R).trace.re
      rw [hr]
      rwa [hr] at l
    · rw [sq,hr,← Matrix.mul_assoc,eqr,← ec]
      exact e
  have a : A = S := by
    calc
      A = S*C := ec
      _ = R*(R*C) := by rw [← Matrix.mul_assoc,eqr]
      _ = S := by rw [← k,eqr]
  exact ⟨a,a.symm ▸ ps,by rw [a,eqs]⟩

theorem rootFidelity_face (hy : Y*Yᴴ ≤ σ)
    (he : rootFidelity ρ σ ≤ (CFC.sqrt ρ * Y).trace.re) :
    CFC.sqrt ρ * Y = CFC.sqrt (CFC.sqrt ρ * σ * CFC.sqrt ρ) ∧
    (CFC.sqrt ρ * Y).PosSemidef ∧
    CFC.sqrt ρ * (σ - Y*Yᴴ) * CFC.sqrt ρ = 0 := by
  let R := CFC.sqrt ρ
  have hr : Rᴴ = R := (CFC.sqrt_nonneg ρ).posSemidef.isHermitian
  have l := (Matrix.le_iff.mp hy).mul_mul_conjTranspose_same R
  rw [hr,Matrix.mul_sub,Matrix.sub_mul] at l
  have q : R*(Y*Yᴴ)*R = (R*Y)*(R*Y)ᴴ := by
    rw [conjTranspose_mul,hr]
    simp only [Matrix.mul_assoc]
  rw [q] at l
  obtain ⟨a,b,c⟩ := gram_trace_face (Matrix.le_iff.mpr l) he
  refine ⟨a,b,?_⟩
  change R*(σ - Y*Yᴴ)*R = 0
  rw [Matrix.mul_sub,Matrix.sub_mul,q,c,sub_self]

end QuantumSpectral

#print axioms QuantumSpectral.gram_trace_face
#print axioms QuantumSpectral.rootFidelity_face
