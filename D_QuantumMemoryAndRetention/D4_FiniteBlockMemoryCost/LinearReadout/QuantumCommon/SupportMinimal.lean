import QuantumCommon.PeakGram

noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory CatalystCenterPetz
open scoped ComplexOrder MatrixOrder Kronecker
variable {d a k : ℕ} {σ : Type}
  {X : σ → Matrix (Fin d) (Fin d) ℂ} {D : σ → Matrix (Fin a) (Fin a) ℂ}
  {E P : Matrix (Fin d) (Fin d) ℂ} {Q : Matrix (Fin a) (Fin a) ℂ}
  {K : Matrix (Fin d × Fin a) (Fin d × Fin a) ℂ}

variable {r : ℕ} {L : Fin r → Matrix (Fin d × Fin a) (Fin d × Fin a) ℂ}
  {J : Matrix (Fin d) (Fin d) ℂ} {T : Matrix (Fin a) (Fin a) ℂ}

/-- Refine *both* projections. On singular inputs it matters that the
second projection stays in the original corner as well. -/
theorem nested_minimal (hp : arcAdmissible L E J T) :
    ∃ P Q, arcAdmissible L E P Q ∧ J * P = P ∧ T * Q = Q ∧
    ∀ P' Q', arcAdmissible L E P' Q' → P * P' = P' → Q * Q' = Q' → P.rank ≤ P'.rank := by
  classical
  let p (n : ℕ) := ∃ P Q, arcAdmissible L E P Q ∧ J * P = P ∧ T * Q = Q ∧ P.rank = n
  have h : ∃ n, p n := ⟨J.rank,J,T,hp,hp.1.2,hp.2.2.2.1.2,rfl⟩
  obtain ⟨P,Q,hpq,hj,ht,hr⟩ := Nat.find_spec h
  refine ⟨P,Q,hpq,hj,ht,?_⟩
  intro B C hbc hb hc
  have hb' : J * B = B := by
    calc
      _ = J * (P * B) := by rw [hb]
      _ = B := by rw [← mul_assoc,hj,hb]
  have hc' : T * C = C := by
    calc
      _ = T * (Q * C) := by rw [hc]
      _ = C := by rw [← mul_assoc,ht,hc]
  exact hr.le.trans (Nat.find_min' h ⟨B,C,hbc,hb',hc',rfl⟩)

theorem nested_gram [NeZero d] [NeZero a] {A : Matrix (Fin d) (Fin d) ℂ}
    {B : Matrix (Fin a) (Fin a) ℂ} (hp : arcAdmissible L E P Q)
    (hm : ∀ P' Q', arcAdmissible L E P' Q' → P * P' = P' → Q * Q' = Q' → P.rank ≤ P'.rank)
    (hl : ∀ j, (L j).IsHermitian)
    (hc : ∀ j, L j * (A ⊗ₖ B) = (A ⊗ₖ B) * L j)
    (ha : P * A * P ≠ 0) (hb : Q * B * Q ≠ 0) :
    ∃ c : ℂ, (P * A * P)ᴴ * (P * A * P) = c • P := by
  obtain ⟨hP,_,hep,hQ,_,hL⟩ := hp
  let U := P * A * P
  let V := Q * B * Q
  have hj (j) : L j * ((Uᴴ * U) ⊗ₖ (Vᴴ * V)) = ((Uᴴ * U) ⊗ₖ (Vᴴ * V)) * L j := by
    have hw : L j * (U ⊗ₖ V) = (U ⊗ₖ V) * L j := by
      unfold U V
      rw [mul_kronecker_mul,mul_kronecker_mul]
      exact Commute.mul_right (Commute.mul_right (hL j) (hc j)) (hL j)
    have hw' : L j * (U ⊗ₖ V)ᴴ = (U ⊗ₖ V)ᴴ * L j := by
      simpa only [conjTranspose_mul, (hl j).eq] using congrArg Matrix.conjTranspose hw.symm
    rw [mul_kronecker_mul, ← conjTranspose_kronecker]
    exact Commute.mul_right hw' hw
  have hu := posSemidef_conjTranspose_mul_self U
  have hv := posSemidef_conjTranspose_mul_self V
  obtain ⟨P',hp'⟩ := peak_exists hu (mt conjTranspose_mul_self_eq_zero.mp ha)
  obtain ⟨Q',hq'⟩ := peak_exists hv (mt conjTranspose_mul_self_eq_zero.mp hb)
  have hf : P * Uᴴ = Uᴴ := by
    simp only [U,conjTranspose_mul,hP.1.eq,← mul_assoc,hP.2]
  have hg : Q * Vᴴ = Vᴴ := by
    simp only [V,conjTranspose_mul,hQ.1.eq,← mul_assoc,hQ.2]
  obtain ⟨hpp,hle,heq⟩ := peak_support hu hp' hP (by rw [← Matrix.mul_assoc,hf])
  have hqq := (peak_support hv hq' hQ (by rw [← Matrix.mul_assoc,hg])).1
  have he' : E * P' = P' := by
    calc
      _ = E * (P * P') := by rw [hpp]
      _ = P' := by rw [← Matrix.mul_assoc,hep,hpp]
  exact heq (le_antisymm hle (hm P' Q' ⟨hp'.1,hp'.2.1,he',hq'.1,hq'.2.1,
    fun j => peak_commute hp' hq' (L j) (hj j)⟩ hpp hqq))

end QuantumCommon
