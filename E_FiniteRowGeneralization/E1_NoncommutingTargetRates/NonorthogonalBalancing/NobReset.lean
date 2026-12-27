import NobResetKeep
import NobResetPure

namespace NonorthogonalBalancing
open Matrix Finset QuantumCommon BlockDiagMemory QCert DirectionalCalibration SymmetricCondition CentralTargetRates CongruentForms
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker

variable {D T : Type} [Fintype D] [DecidableEq D]

theorem reset_shared (m g : ℕ) (P : T → Sq D) (hp : ∀ i, P i * P i = P i)
    (x : D → ℂ) (hx : star x ⬝ᵥ x = 1) (h : ∀ i, P i *ᵥ x = x) :
    ∃ (C : SlotSets m (2*g) → Type) (_ : ∀ j, Fintype (C j))
      (R : ∀ j, C j → (j.val → D) → Matrix (Fin m → D) ((Fin m → D) × Unit) ℂ),
      (∀ j, ∑ c, ∑ u, (R j c u)ᴴ * R j c u = 1) ∧
      (∀ j (A : Sq (j.val → D)), (∑ c, ∑ u, ∑ v, A u v • ((R j c u)ᴴ * R j c v)) =
        slotEmbed j.val A ⊗ₖ (1:Sq Unit)) ∧
      (∀ j c u, slotDegree (2*g) (R j c u)) ∧
      ∀ j c u i, Tens m (P i) * R j c u * (Tens m (P i) ⊗ₖ (1:Sq Unit)) =
        R j c u * (Tens m (P i) ⊗ₖ (1:Sq Unit)) := by
  apply reset_build m g P (fun _ => (1:Sq Unit)) hp
  intro j
  refine ⟨Unit,inferInstance,fun _ => pureCol (A := ↥j.val) x,?_,?_⟩
  · simpa only [Fintype.sum_unique] using pure_gram (A := ↥j.val) x hx
  intro c i
  rw [pure_fixed x (P i) (h i)]

theorem reset_supplied (m g : ℕ) (P : T → Sq D) (hp : ∀ i, P i * P i = P i)
    (Q : T → Sq (Fin (2*g) → D)) (hq : ∀ i, Tens (2*g) (P i) * Q i = Q i) :
    ∃ (C : SlotSets m (2*g) → Type) (_ : ∀ j, Fintype (C j))
      (R : ∀ j, C j → (j.val → D) → Matrix (Fin m → D) ((Fin m → D) × (Fin (2*g) → D)) ℂ),
      (∀ j, ∑ c, ∑ u, (R j c u)ᴴ * R j c u = 1) ∧
      (∀ j (A : Sq (j.val → D)), (∑ c, ∑ u, ∑ v, A u v • ((R j c u)ᴴ * R j c v)) =
        slotEmbed j.val A ⊗ₖ (1:Sq (Fin (2*g) → D))) ∧
      (∀ j c u, slotDegree (2*g) (R j c u)) ∧
      ∀ j c u i, Tens m (P i) * R j c u * (Tens m (P i) ⊗ₖ Q i) =
        R j c u * (Tens m (P i) ⊗ₖ Q i) := by
  apply reset_build m g P Q hp
  intro j
  obtain ⟨e,he⟩ := keep_split (D := D) j.val j.property
  refine ⟨_,inferInstance,keepCol e,keep_gram e,?_⟩
  intro c i
  apply keep_legal e c _ _ _ _ _ (he (P i)) (hq i)
  rw [reset_pow_mul,hp]

end NonorthogonalBalancing
