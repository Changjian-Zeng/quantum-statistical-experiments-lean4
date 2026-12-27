import CtRoutes
import CtTrimTags

namespace CentralTargetRates
open Matrix QuantumCommon QCert BlockDiagMemory Finset Filter Topology CatalystCenterPetz
open scoped MatrixOrder ComplexOrder ENNReal Kronecker
variable {T I J D : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    {X : T → Sq I} {Y : T → Sq J}

open scoped Classical
variable [Fintype D] [DecidableEq D] {k m : ℕ}
local notation "W" => Fin m → D
local notation "U" => Fin k → D
local notation "H" => Unit ⊕ Fin k

scoped notation "TailMass" => (fun {D : Type} [Fintype D] [DecidableEq D] {m k : ℕ}
    (q : D → ℝ) (A : Set D) (R : (Fin m → D) → Fin k ↪o Fin m) (u : Fin k → D) =>
    ∑ w, ite (¬MainWord A k w ∧ w ∘ R w = u) (law q m w) 0)

theorem split_paths (P : W → CPMap I (Fin m → J))
    (ht : ∑ w, (P w).krausSum = 1)
    {z : T → D → ℝ} {ρ : T → D → Sq J} (hr : ∀ i a, IsQuantumState (ρ i a))
    (h : ∀ w i, (P w).apply (X i) = (law (z i) m w : ℂ) • SlotTensor (ρ i ∘ w))
    (A : Set D) (S : W → Fin (k+1) ↪o Fin m) (R : W → Fin k ↪o Fin m) :
    ∃ Q : W → CPMap I (Fin k → J),
      (∑ w, (Q w).krausSum) ≤ 1 ∧
      (∀ w i, (Q w).apply (X i) =
        ((ite (MainWord A k w) 0 (law (z i) m w) : ℝ) : ℂ) • SlotTensor (ρ i ∘ (w ∘ R w))) ∧
      (∀ i u, ByTag (fun w => w ∘ R w) (fun w => (Q w).apply (X i)) u =
        (TailMass (z i) A R u : ℂ) • SlotTensor (ρ i ∘ u)) ∧
      ∀ p : U → H → ℝ, (∀ v a, 0 ≤ p v a) → (∀ v, ∑ a, p v a = 1) →
        ∃ M : U → CPMap I (Fin k → J),
          (∑ u, (M u).krausSum) + ∑ w, (Q w).krausSum = 1 ∧
          ∀ u i, (M u).apply (X i) =
            (SlotMass (PickMass (z i) A S) p u : ℂ) • SlotTensor (ρ i ∘ u) := by
  choose N hn hn' using fun w => read_keep P hr h w (R w).toEmbedding
  choose Q hq hq' using fun w => trim_scale (N w)
    (r := ite (MainWord A k w) 0 1) (by split <;> norm_num)
  have hQ (w i) : (Q w).apply (X i) =
      ((ite (MainWord A k w) 0 (law (z i) m w) : ℝ) : ℂ) • SlotTensor (ρ i ∘ (w ∘ R w)) := by
    rw [hq',hn']
    by_cases hm : MainWord A k w <;> simp [hm]
  refine ⟨Q,?_,hQ,?_,?_⟩
  · rw [← ht]
    refine sum_le_sum fun w _ => ?_
    rw [hq,hn]
    by_cases hm : MainWord A k w
    · simpa [hm] using (branch_positive (P w)).nonneg
    · simp [hm]
  · intro i u
    simp only [Complex.ofReal_sum,Finset.sum_smul,hQ]
    refine sum_congr rfl fun w _ => ?_
    by_cases hm : MainWord A k w <;> by_cases he : w ∘ R w = u <;> simp [hm,he]
  intro p hp hs
  choose g hg using fun w a => select_cut (D := D) (S w) a
  choose F hf hf' using fun w a => read_keep P hr h w (g w a)
  let q := fun w a => ite (MainWord A k w) (p (HeadOf S w) a) 0
  obtain ⟨M,hM,hm⟩ := gather_routed F (fun w => (P w).krausSum) hf
    (q := q) (fun w a => by unfold q; split; exact hp _ _; exact le_rfl)
    (fun w a => CutWord (HeadOf S w) (LastOf S w) a) (fun i => law (z i) m)
    (fun i u => SlotTensor (ρ i ∘ u)) (X := X) (by
      intro w a i
      rw [hf',hg])
  refine ⟨M,?_,fun u i => by rw [hm]; unfold q; rw [routed_mass]⟩
  rw [hM,← sum_add_distrib,← ht]
  refine sum_congr rfl fun w _ => ?_
  rw [hq,hn]
  by_cases he : MainWord A k w <;> simp [he,q,hs]

end CentralTargetRates
