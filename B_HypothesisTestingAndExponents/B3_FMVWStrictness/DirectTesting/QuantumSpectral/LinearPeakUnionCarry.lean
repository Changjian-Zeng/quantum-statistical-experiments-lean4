import QuantumSpectral.LinearPeakUnion

/-! Support containment via left annihilators, separation, and rank-one intersections. -/
noncomputable section
namespace QuantumSpectral
open Matrix
open scoped MatrixOrder ComplexOrder
variable {m : ℕ} {P Q B X : Space m} {r : ℝ}

def carried (B X : Space m) : Prop := ∀ Q : Space m, Q*B = 0 → Q*X = 0

theorem carried_gram (_hb : B.PosSemidef) (h : X*Xᴴ ≤ Real.exp r • B) : carried B X := by
  intro Z hz
  have t := (Matrix.le_iff.mp h).mul_mul_conjTranspose_same Z
  rw [Matrix.mul_sub,Matrix.mul_smul,hz,smul_zero,Matrix.sub_mul,Matrix.zero_mul] at t
  have le : Z*(X*Xᴴ)*Zᴴ ≤ 0 := Matrix.le_iff.mpr t
  have e : Z*(X*Xᴴ)*Zᴴ = (Z*X)*(Z*X)ᴴ := by
    rw [conjTranspose_mul]
    simp only [Matrix.mul_assoc]
  rw [e] at le
  exact self_mul_conjTranspose_eq_zero.mp
    (le_antisymm le (posSemidef_self_mul_conjTranspose (Z*X)).nonneg)

theorem poly_cut (h : ¬carried B X) :
    ∃ p : Space m → ℂ, Poly p ∧ p X ≠ 0 ∧ ∀ Y, carried B Y → p Y = 0 := by
  unfold carried at h
  push Not at h
  obtain ⟨Z,hz,n⟩ := h
  have u : ∃ i j, (Z*X) i j ≠ 0 := by
    by_contra! k
    exact n (Matrix.ext k)
  obtain ⟨i,j,ne⟩ := u
  refine ⟨fun Y => (Z*Y) i j,?_,ne,fun Y hy =>
    congrArg (fun A : Space m => A i j) (hy Z hz)⟩
  simp only [Matrix.mul_apply]
  apply poly_sum
  intro k
  exact (Poly.const _).mul (Poly.entry k j)

theorem carried_of_idem_iff (pp : P*P = P) : carried P X ↔ P*X = X := by
  constructor
  · intro h
    have k := h (1-P) (by rw [Matrix.sub_mul,Matrix.one_mul,pp,sub_self])
    rw [Matrix.sub_mul,Matrix.one_mul,sub_eq_zero] at k
    exact k.symm
  · intro h Z hz
    rw [← h,← Matrix.mul_assoc,hz,Matrix.zero_mul]

private theorem carried_normal {D : Space m} (hp : P ∈ flatStates m) (pp : P*P=P)
    (x : carried P X) (hd : D ∈ flatStates m) {a : ℝ} (he : D = a • (X*Xᴴ)) : D = P := by
  have hs := hp.1.isHermitian.eq
  have px := (carried_of_idem_iff pp).mp x
  have pd : P*D = D := by
    rw [he,Matrix.mul_smul,← Matrix.mul_assoc,px]
  have dp : D*P = D := by
    have k := congrArg conjTranspose pd
    rwa [conjTranspose_mul,hd.1.isHermitian.eq,hs] at k
  have k := (state_effect hd.1 hd.2).2.mul_mul_conjTranspose_same P
  rw [hs,Matrix.mul_sub,Matrix.mul_one,pd,Matrix.sub_mul,pp,dp] at k
  exact gram_eq_of_trace (Matrix.le_iff.mpr k) (by rw [hp.2,hd.2])

/-- Distinct trace-one orthogonal projections have no common nonzero supported
matrix, even when the projections are not orthogonal to each other. -/
theorem carried_disjoint (hp : P ∈ flatStates m) (hq : Q ∈ flatStates m)
    (pp : P*P=P) (qq : Q*Q=Q) (ne : P ≠ Q) (x : carried P X) (y : carried Q X) : X = 0 := by
  by_contra nz
  have pos : 0 < sq X := by
    have n := (Complex.nonneg_iff.mp (posSemidef_conjTranspose_mul_self X).trace_nonneg).1
    exact lt_of_le_of_ne n (fun e => nz (eq_zero_of_sq X e.symm))
  have e : (X*Xᴴ).trace = (sq X : ℂ) := by
    rw [trace_mul_comm]
    exact Complex.ext rfl (Complex.nonneg_iff.mp
      (posSemidef_conjTranspose_mul_self X).trace_nonneg).2.symm
  have hd : (sq X)⁻¹ • (X*Xᴴ) ∈ flatStates m := by
    refine ⟨(posSemidef_self_mul_conjTranspose X).smul (inv_pos.mpr pos).le,?_⟩
    rw [trace_smul,e,Complex.real_smul,Complex.ofReal_inv,
      inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr pos.ne')]
  exact ne ((carried_normal hp pp x hd rfl).symm.trans (carried_normal hq qq y hd rfl))

end QuantumSpectral

#print axioms QuantumSpectral.carried
#print axioms QuantumSpectral.carried_gram
#print axioms QuantumSpectral.poly_cut
#print axioms QuantumSpectral.carried_of_idem_iff
#print axioms QuantumSpectral.carried_disjoint
