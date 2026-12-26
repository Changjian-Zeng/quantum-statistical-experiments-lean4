import QuantumCommon.PairedBranch

noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory CatalystCenterPetz
open scoped ComplexOrder MatrixOrder Kronecker
variable {d a k : ℕ} {σ : Type}
  {X : σ → Matrix (Fin d) (Fin d) ℂ} {D : σ → Matrix (Fin a) (Fin a) ℂ}
  {E P : Matrix (Fin d) (Fin d) ℂ} {Q : Matrix (Fin a) (Fin a) ℂ}
  {K : Matrix (Fin d × Fin a) (Fin d × Fin a) ℂ}

variable {r : ℕ} {L : Fin r → Matrix (Fin d × Fin a) (Fin d × Fin a) ℂ}

def arcAdmissible (L : Fin r → Matrix (Fin d × Fin a) (Fin d × Fin a) ℂ)
    (E P : Matrix (Fin d) (Fin d) ℂ) (Q : Matrix (Fin a) (Fin a) ℂ) : Prop :=
  IsOrthProj P ∧ P ≠ 0 ∧ E * P = P ∧ IsOrthProj Q ∧ Q ≠ 0 ∧
  ∀ j, L j * (P ⊗ₖ Q) = (P ⊗ₖ Q) * L j

theorem arc_minimal [NeZero a] (he : IsOrthProj E) (hn : E ≠ 0)
    (h : ∀ j, L j * (E ⊗ₖ (1 : Matrix (Fin a) (Fin a) ℂ)) =
      (E ⊗ₖ (1 : Matrix (Fin a) (Fin a) ℂ)) * L j) :
    ∃ P Q, arcAdmissible L E P Q ∧ ∀ P' Q', arcAdmissible L E P' Q' → P.rank ≤ P'.rank := by
  classical
  let p (n : ℕ) := ∃ P Q, arcAdmissible L E P Q ∧ P.rank = n
  have hex : ∃ n, p n := ⟨E.rank,E,1,⟨he,hn,he.2,⟨by simp,one_mul _⟩,one_ne_zero,h⟩,rfl⟩
  obtain ⟨P,Q,hpq,heq⟩ := Nat.find_spec hex
  exact ⟨P,Q,hpq,fun P' Q' h' => heq.le.trans (Nat.find_min' hex ⟨P',Q',h',rfl⟩)⟩

/-- Restrict both sides of the resolution to a chosen irreducible
summand. The restricted terms need not be projections. -/
theorem arc_cut [NeZero d] [NeZero a] (hx : ∀ i, (X i).PosDef) (hd : ∀ i, (D i).PosDef)
    (he : IsMinProjIn (rowComm X) E)
    (h : ViaMemory k (fun i => X i ⊗ₖ D i) (fun i => X i ⊗ₖ D i)) :
    ∃ r, ∃ L : Fin r → Matrix (Fin d × Fin a) (Fin d × Fin a) ℂ,
      (∑ j, L j = E ⊗ₖ (1 : Matrix (Fin a) (Fin a) ℂ)) ∧
      (∀ j, (L j).IsHermitian) ∧ (∀ j, (L j).rank ≤ k) ∧
      (∀ j i, L j * (X i ⊗ₖ D i) = (X i ⊗ₖ D i) * L j) ∧
      ∀ j, L j * (E ⊗ₖ (1 : Matrix (Fin a) (Fin a) ℂ)) =
        (E ⊗ₖ (1 : Matrix (Fin a) (Fin a) ℂ)) * L j := by
  let T := E ⊗ₖ (1 : Matrix (Fin a) (Fin a) ℂ)
  have hT : Tᴴ = T := by
    unfold T
    rw [conjTranspose_kronecker,show Eᴴ = E from he.1.2.1,
      conjTranspose_one]
  have ht : T * T = T := by unfold T;rw [← mul_kronecker_mul, he.1.2.2, one_mul]
  have hh (i) : Commute T (X i ⊗ₖ D i) := by
    change T * _ = _ * T
    unfold T
    rw [← mul_kronecker_mul, ← mul_kronecker_mul,one_mul,mul_one,he.1.1 i]
  obtain ⟨r,K,hu,hr,hk,_,hc⟩ := memory_projections _ (fun i =>
    ((hx i).kronecker (hd i)).posSemidef) h
  refine ⟨r, fun j => T * K j * T,?_,?_,?_,?_,?_⟩
  · rw [← Matrix.sum_mul,← Matrix.mul_sum,hu,mul_one,ht]
  · intro j
    simp only [IsHermitian,conjTranspose_mul,hT,(hk j).eq,Matrix.mul_assoc]
  · exact fun j => (memory_factor_rank _ _ _).trans (hr j)
  · exact fun j i => ((hh i).mul_left (hc j i)).mul_left (hh i)
  · intro j
    change T * K j * T * T = T * (T * K j * T)
    rw [Matrix.mul_assoc,ht,← Matrix.mul_assoc,← Matrix.mul_assoc,ht]

end QuantumCommon
