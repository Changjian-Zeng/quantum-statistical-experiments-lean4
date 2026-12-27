import NobSmall

namespace NonorthogonalBalancing
open Matrix Finset QuantumCommon BlockDiagMemory QCert DirectionalCalibration SymmetricCondition CentralTargetRates CongruentForms
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker

variable {C D T B : Type} [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D] [Nonempty D]
  [Fintype T] [DecidableEq T] [Nonempty T] [Fintype B] [DecidableEq B] [Nonempty B]
  {m g L l : ℕ}

theorem balance_from_exclusion
    (V : T → Sq C) (hs : ∀ i, (V i)ᴴ = V i) (hv : ∀ i, V i * V i = V i)
    {μ : ℝ} (hu : μ ≤ 1) (hμ : μ • (1:Sq C) ≤ ExclusionMean V)
    (hl : (Fintype.card T:ℝ) * l ≤ μ * L/2)
    (A : T → Sq (Fin L → C))
    (ha : ∀ i, LinearMap.range (A i).mulVecLin ≤ exclusionDomain (V i) L l)
    (P : T → Sq D) (hp : ∀ i, P i * P i = P i) (Z : T → Sq ((Fin m → D) × B))
    (W : T → CPTPMap ((Fin m → D) × B) (Fin m → D))
    (hw : ∀ a, krausDegree g (W a).toCPMap)
    (hz : ∀ a k i, i ≠ a → Tens m (P i) * (W a).kraus k * Z i = (W a).kraus k * Z i)
    (H : Sq (Fin L → C)) {η : ℝ} (hd : ‖H-1‖ ≤ η) (hd' : Hᴴ = H)
    (hc : 2*(η+Real.exp (-μ * L/8))*(Fintype.card T:ℝ)*Fintype.card B *
      slotCount m g (Fintype.card D) * (maskCount m g:ℝ)^2 * (Fintype.card D:ℝ)^(2*g) ≤ 1/2) :
    (∀ Y : T → Sq D, (∀ i, P i * Y i = Y i) →
      ∃ M : CPMap ((Fin L → C) × ((Fin m → D) × B) × (Fin (2*g) → D)) (Fin m → D),
      M.krausSum = H ⊗ₖ (1:Sq (((Fin m → D) × B) × (Fin (2*g) → D))) ∧
      (∀ k, slotDegree (3*g) ((M.kraus k).submatrix id (balOrd _ _ _ _))) ∧
      ∀ k i, Tens m (P i) * M.kraus k * (A i ⊗ₖ (Z i ⊗ₖ Tens (2*g) (Y i))) =
        M.kraus k * (A i ⊗ₖ (Z i ⊗ₖ Tens (2*g) (Y i)))) ∧
    (∀ x : D → ℂ, star x ⬝ᵥ x = 1 → (∀ i, P i *ᵥ x = x) →
      ∃ M : CPMap ((Fin L → C) × ((Fin m → D) × B) × Unit) (Fin m → D),
      M.krausSum = H ⊗ₖ (1:Sq (((Fin m → D) × B) × Unit)) ∧
      (∀ k, slotDegree (3*g) ((M.kraus k).submatrix id (balOrd _ _ _ _))) ∧
      ∀ k i, Tens m (P i) * M.kraus k * (A i ⊗ₖ (Z i ⊗ₖ (1:Sq Unit))) =
        M.kraus k * (A i ⊗ₖ (Z i ⊗ₖ (1:Sq Unit)))) := by
  obtain ⟨U,he,ht,hb⟩ := exclusion_test V hs hv hu hμ L l hl
  have hu' (i : T) := exclusion_zero (he i) (A i) (ha i)
  have hn : 0 ≤ Real.exp (-μ * L/8) := (Real.exp_pos _).le
  have hsmall := small_defect m g _ _ _ Fintype.card_pos Fintype.card_pos Fintype.card_pos
    hn ((norm_nonneg _).trans hd) hc
  constructor
  · intro Y hy
    refine balance_supplied P Z W hw hz U H A hn hsmall hb ht hd hd' hu' hp
      (fun i => Tens (2*g) (Y i)) ?_ hc
    intro i
    rw [← tens_mul,hy]
  · intro x hx h
    exact balance_shared P Z W hw hz U H A hn hsmall hb ht hd hd' hu' hp x hx h hc

end NonorthogonalBalancing
