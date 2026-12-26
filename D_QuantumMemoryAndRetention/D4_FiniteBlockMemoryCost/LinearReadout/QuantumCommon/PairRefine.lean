import QuantumCommon.RightRefine
import QuantumCommon.SupportMinimal
import QuantumCommon.SupportWord
import QuantumCommon.PolarScalar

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

open Filter Topology
theorem pair_refine (had : arcAdmissible L E J T) :
    ∃ P Q, arcAdmissible L E P Q ∧ J * P = P ∧ T * Q = Q ∧
    (∀ P' Q', arcAdmissible L E P' Q' → P * P' = P' → Q * Q' = Q' → P.rank ≤ P'.rank) ∧
    (∀ P' Q', arcAdmissible L E P' Q' → P * P' = P' → Q * Q' = Q' → Q.rank ≤ Q'.rank) := by
  obtain ⟨U,V,hu,hju,htv,hmu⟩ := nested_minimal had
  obtain ⟨P,Q,hp,hup,hvq,hmq⟩ := right_minimal hu
  have down {m : ℕ} {A B C : Matrix (Fin m) (Fin m) ℂ}
      (h : A * B = B) (h' : B * C = C) : A * C = C := by
    calc
      _ = A * (B * C) := by rw [h']
      _ = C := by rw [← Matrix.mul_assoc,h,h']
  refine ⟨P,Q,hp,down hju hup,down htv hvq,?_,hmq⟩
  intro R S hr hpr hqs
  have hle : P.rank ≤ U.rank := by
    calc
      _ = (U * P).rank := by rw [hup]
      _ ≤ _ := Matrix.rank_mul_le_left _ _
  exact hle.trans (hmu R S hr (down hup hpr) (down hvq hqs))

/-- Once the auxiliary factor is constant, a linear interpolation
from the projection suffices. The original operator may vanish. -/
theorem pair_linear [NeZero d] [NeZero a] {W : Matrix (Fin d) (Fin d) ℂ}
    (hp : arcAdmissible L E P Q)
    (hm : ∀ P' Q', arcAdmissible L E P' Q' → P * P' = P' → Q * Q' = Q' → P.rank ≤ P'.rank)
    (hl : ∀ j, (L j).IsHermitian)
    (hc : ∀ j, L j * (W ⊗ₖ Q) = (W ⊗ₖ Q) * L j)
    (hw : P * W = W) (hw' : W * P = W) : ∃ c : ℂ, W = c • P := by
  let A (z : ℂ) := (1-z) • P + z • W
  have h0 : A 0 = P := by simp [A]
  have h1 : A 1 = W := by simp [A]
  have hs : arcEntire A := by
    intro i j
    change Differentiable ℂ (fun z => (1-z) * P i j + z * W i j)
    fun_prop
  obtain ⟨hP,hn,_,hQ,hq,hc'⟩ := id hp
  have ha (z) : P * A z = A z := by
    simp only [A,Matrix.mul_add,Matrix.mul_smul,hP.2,hw]
  have hb (z) : A z * P = A z := by
    simp only [A,Matrix.add_mul,Matrix.smul_mul,hP.2,hw']
  rw [← h1]
  apply polar_scalar A hs h0 hP.1 ha
  filter_upwards [support_near hs (by rwa [h0])] with z hz
  have hh (j) : L j * (A z ⊗ₖ Q) = (A z ⊗ₖ Q) * L j := by
    have he : A z ⊗ₖ Q = (1-z) • (P ⊗ₖ Q) + z • (W ⊗ₖ Q) := by
      ext i t
      change ((1-z) * P i.1 t.1 + z * W i.1 t.1) * Q i.2 t.2 =
        (1-z) * (P i.1 t.1 * Q i.2 t.2) + z * (W i.1 t.1 * Q i.2 t.2)
      ring
    rw [he,Matrix.mul_add,Matrix.add_mul,Matrix.mul_smul,Matrix.mul_smul,
      Matrix.smul_mul,Matrix.smul_mul,hc',hc]
  simpa only [ha,hb] using nested_gram hp hm hl hh (by rwa [ha,hb]) (by rwa [hQ.2,hQ.2])

end QuantumCommon
