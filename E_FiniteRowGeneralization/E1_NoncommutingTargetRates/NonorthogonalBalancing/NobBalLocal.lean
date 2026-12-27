import NobBalMain
import NobBalSpace
import NobBalBound

namespace NonorthogonalBalancing
open Matrix Finset QuantumCommon BlockDiagMemory QCert DirectionalCalibration SymmetricCondition CentralTargetRates CongruentForms
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker

variable {D T I B E F S : Type} [Fintype D] [DecidableEq D] [Nonempty D] [Fintype B]
    [DecidableEq B] [Fintype T] [Nonempty T] [Fintype E] [DecidableEq E]
    [Fintype F] [DecidableEq F] [Fintype S] [DecidableEq S] {m g : ℕ}

theorem bal_local {K : Type} [Fintype K] [Nonempty K]
    (tag : T → I) (P : I → Sq D) (Z : I → Sq ((Fin m → D) × B))
    (V : T → K → Matrix (Fin m → D) ((Fin m → D) × B) ℂ)
    (hv : ∀ a, ∑ k, (V a k)ᴴ * V a k = 1)
    (hdeg : ∀ a k, slotDegree g (V a k))
    (hs : ∀ a k i, i ≠ tag a → Tens m (P i) * V a k * Z i = V a k * Z i)
    (U : T → Matrix F E ℂ) (H : Sq E) (A : I → Sq E) (Q : I → Sq S)
    {θ η : ℝ} (hθ : 0 ≤ θ) (ht : θ ≤ 1/2)
    (hl : (1-θ) • (1:Sq E) ≤ ∑ a, (U a)ᴴ * U a)
    (hu : ∑ a, (U a)ᴴ * U a ≤ 1) (hd : ‖H-1‖ ≤ η) (hd' : Hᴴ = H)
    (ha : ∀ i, U i * A (tag i) = 0)
    {C : SlotSets m (2*g) → Type} [∀ j, Fintype (C j)]
    (R : ∀ j, C j → (j.val → D) → Matrix (Fin m → D) ((Fin m → D) × S) ℂ)
    (hr : ∀ j, ∑ c, ∑ u, (R j c u)ᴴ * R j c u = 1)
    (hb : ∀ j (M : Sq (j.val → D)), (∑ c, ∑ u, ∑ v, M u v • ((R j c u)ᴴ * R j c v)) =
        slotEmbed j.val M ⊗ₖ (1:Sq S))
    (hdg : ∀ j c u, slotDegree (2*g) (R j c u))
    (hfix : ∀ j c u i, Tens m (P i) * R j c u * (Tens m (P i) ⊗ₖ Q i) =
        R j c u * (Tens m (P i) ⊗ₖ Q i))
    (N : T → K → T → K → ∀ j : SlotSets m (2*g), Sq (j.val → D))
    (hn : ∀ a k b l, (∑ j, slotEmbed j.val (N a k b l j)) = V a k * (V b l)ᴴ)
    (hn' : ∀ a k b l j, ‖N a k b l j‖ ≤ (Fintype.card D:ℝ)^(2*g))
    (hc : 2*(θ+η)*Fintype.card T * Fintype.card K * maskCount m g *
      (Fintype.card D:ℝ)^(2*g) ≤ 1) :
    ∃ M : CPMap (E × ((Fin m → D) × B) × S) (Fin m → D),
      M.krausSum = H ⊗ₖ (1:Sq (((Fin m → D) × B) × S)) ∧
      (∀ k, slotDegree (3*g) ((M.kraus k).submatrix id (balOrd _ _ _ _))) ∧
      ∀ k i, Tens m (P i) * M.kraus k * (A i ⊗ₖ (Z i ⊗ₖ Q i)) =
        M.kraus k * (A i ⊗ₖ (Z i ⊗ₖ Q i)) := by
  let inst : Nonempty (SlotSets m (2*g)) := ⟨⟨∅,by simp⟩⟩
  have hN (a k b l) :
      (∑ j, ∑ c, ∑ u, ∑ v, N a k b l j u v • ((R j c u)ᴴ * R j c v)) =
        (V a k * (V b l)ᴴ) ⊗ₖ (1:Sq S) := by
    rw [← hn,bal_kron_sum]
    exact Finset.sum_congr rfl (fun j _ => hb j _)
  have hG (p : T × K) (j : SlotSets m (2*g)) (c : C j) (i : F × (j.val → D)) :
      balLast U V R p j c i ∈ balSpace m (3*g) P A Z Q := by
    refine ⟨bal_wire_degree _ _ (hdeg _ _) (hdg _ _ _),fun t => ?_⟩
    apply bal_row_support _ _ _ _ _ _ _ _ _ (hfix _ _ _ _)
    by_cases eq : t = tag p.1
    · exact Or.inl (eq ▸ ha _)
    exact Or.inr (hs _ _ _ eq)
  rw [← mask_card] at hc
  obtain ⟨M,hM,hm⟩ := balance_columns U V R N H (balSpace m (3*g) P A Z Q)
    hθ ht (by simpa only [Complex.coe_smul] using hl) hu hd hd' hv hr hN hn' hc hG
  exact ⟨M,hM,fun k => (hm k).1,fun k => (hm k).2⟩

end NonorthogonalBalancing
