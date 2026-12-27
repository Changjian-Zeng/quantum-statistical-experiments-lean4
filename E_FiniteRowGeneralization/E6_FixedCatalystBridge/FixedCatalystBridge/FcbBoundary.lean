import FcbPPhase
import FcbZero

namespace FixedCatalystBridge
open Matrix QuantumCommon BlockDiagMemory QCert CatalyticStructure

variable {I D T : Type} [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D]
    [Nonempty T] {X : T → Sq I} {Y : T → Sq D}

theorem pure_target_no_catalysis (hx : ∀ i, IsQuantumState (X i))
    (hy : ∀ i, ∃ y : D → ℂ, star y ⬝ᵥ y = 1 ∧ Y i = vecProj y) :
    commonCatalyticBlocks X Y = plainBlocks X Y ∧
    ∀ {G : Type} [Fintype G] [DecidableEq G] {K : T → Sq G},
      (∀ i, IsQuantumState (K i)) → (∃ v : G → ℂ, star v ⬝ᵥ v = 1 ∧
        ∀ i, v ∈ LinearMap.range (K i).mulVecLin) →
      fixedBlocks X Y K = plainBlocks X Y := by
  choose y hu he using hy
  rw [funext he]
  constructor
  · exact funext fun n => funext fun m => propext (pure_target_iff hx hu n m)
  rintro G _ _ K hk ⟨v,hv,hr⟩
  exact funext fun n => funext fun m => propext
    ⟨pure_target_vector hx hu hk hv hr,fun f => exact_kron f (exact_id K)⟩

theorem pure_source_all_lengths [Fintype T] {x : T → I → ℂ} {n m : ℕ}
    (hx : ∀ i, star (x i) ⬝ᵥ x i = 1) (hy : ∀ i, IsQuantumState (Y i)) :
    preparedBlocks (fun i => vecProj (x i)) Y n m ↔
      ∀ i j, 0 < n ∨ star (x i) ⬝ᵥ x j ≠ 0 →
        ‖star (x i) ⬝ᵥ x j‖^n ≤ rootFidelity (Y i) (Y j)^m := by
  constructor
  · intro h i j hn
    rw [← rootFidelity_vecProj]
    exact prepared_fidelity (fun i => ray_state (hx i)) hy h i j
      (hn.imp_right (fun ht => by rw [rootFidelity_vecProj]; exact norm_pos_iff.mpr ht))
  intro h
  rcases Nat.eq_zero_or_pos n with rfl|hn
  · apply (pure_source_zero hx hy m).mpr
    intro i j hij
    apply row_fidelity_equal (tensorPowerMat_isQuantumState (hy i) m)
      (tensorPowerMat_isQuantumState (hy j) m)
    rw [mean_fid_power (hy i).1 (hy j).1]
    simpa only [pow_zero] using h i j (Or.inr hij)
  exact (pure_source_prepared_iff hx hy hn).mpr (fun i j => h i j (Or.inl hn))

end FixedCatalystBridge
