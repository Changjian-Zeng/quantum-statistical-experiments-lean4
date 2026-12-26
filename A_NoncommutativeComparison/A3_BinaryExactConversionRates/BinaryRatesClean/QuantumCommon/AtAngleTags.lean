import QuantumCommon.AtAnglePack
noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory QCert
open scoped MatrixOrder ComplexOrder
set_option maxHeartbeats 1800000

variable {I : Type} [Fintype I] {Z : Fin 2 → Sq I}

/-- Three nested spectral choices, with the same bound on the size of each
spectrum. Individual inner spectra are allowed to be empty. -/
theorem atAngle_tags_bound (hZ : ∀ i, IsQuantumState (Z i)) (hne : Z 0 * Z 1 ≠ 0)
    (R : Sq I → Prop) (k : ℕ) (hz : ∀ i, R (Z i))
    (hp : ∀ P Q, R P → R Q → R (P*Q*P))
    (hspec : ∀ M : Sq I, R M → M.PosSemidef →
      ∃ (α : Type) (_ : Fintype α) (v : α → ℝ) (E : α → Sq I),
        AtSpectrum M v E ∧ Fintype.card α ≤ k ∧ ∀ i, R (E i)) :
    ∃ (D : Type) (_ : Fintype D) (_ : Nonempty D) (s : Fin 2 → Sq I)
      (P : Fin 2 → D → Sq I) (E : D → Sq I) (v : Fin 2 → D → ℝ) (c : D → ℝ),
      AtAngleTags Z s P E v c ∧ Fintype.card D ≤ k^3 := by
  classical
  obtain ⟨α,a,l,P,hP,hα,rP⟩ := hspec _ (hz 0) (hZ 0).1
  obtain ⟨β,b,m,Q,hQ,hβ,rQ⟩ := hspec _ (hz 1) (hZ 1).1
  choose γ G w B hB hg _ using fun z : α × β => hspec _
    (hp _ _ (rP z.1) (rQ z.2)) (atAngle_pqp (hP.herm _) (hQ.herm _) (hQ.idem _))
  let _ : ∀ z, Fintype (γ z) := G
  obtain ⟨s,T,E,v,c,H⟩ := atAngle_pack hP hQ hB
  refine ⟨Σ z, γ z, inferInstance, H.nonempty hZ hne, s,T,E,v,c,H,?_⟩
  rw [Fintype.card_sigma]
  calc
    _ ≤ ∑ _ : α × β, k := Finset.sum_le_sum fun z _ => hg z
    _ = Fintype.card α * Fintype.card β * k := by simp [Fintype.card_prod]
    _ ≤ k * k * k := Nat.mul_le_mul_right _ (Nat.mul_le_mul hα hβ)
    _ = k^3 := by ring

theorem atAngle_tags [DecidableEq I] (hZ : ∀ i, IsQuantumState (Z i)) (hne : Z 0 * Z 1 ≠ 0) :
    ∃ (D : Type) (_ : Fintype D) (_ : Nonempty D) (s : Fin 2 → Sq I)
      (P : Fin 2 → D → Sq I) (E : D → Sq I) (v : Fin 2 → D → ℝ) (c : D → ℝ),
      AtAngleTags Z s P E v c ∧ Fintype.card D ≤ (Fintype.card I)^3 := by
  refine atAngle_tags_bound hZ hne (fun _ => True) _ (fun _ => trivial)
    (fun _ _ _ _ => trivial) (fun M _ h => ?_)
  obtain ⟨α,a,v,E,hs,hc⟩ := atAngle_spectrum_bound h
  exact ⟨α,a,v,E,hs,hc,fun _ => trivial⟩

end QuantumCommon
