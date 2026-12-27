import FcbLRepeated

namespace FixedCatalystBridge
open Matrix Finset QuantumCommon BlockDiagMemory QCert CriticalBlockStructure CatalyticStructure
open scoped MatrixOrder ComplexOrder Kronecker

variable {T I D H : Type} [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D]
  [Fintype H] [DecidableEq H] {X : T → Sq I} {Y : T → Sq D} {K : T → Sq H}
  {a b n m : ℕ}

variable {q p d : ℕ}

def rootFamily (X : T → Sq I) (Y : T → Sq D) (q p d : ℕ) (i : T)
    (c : ℂ := ((1 / (d : ℝ) : ℝ) : ℂ)) :
    Sq (AuxSpace (Fin q → I) (Fin p → D) d d) :=
  directFamily (fun i => tensorPowerMat (X i) q) (fun i => tensorPowerMat (Y i) p) d d i c

abbrev auxDecision {I D : Type} [DecidableEq I] [DecidableEq D] {a b : ℕ} :
    DecidableEq (AuxSpace I D a b) := inferInstance

attribute [local instance] auxDecision

theorem fixed_root_prepared (hx : ∀ i, IsQuantumState (X i)) (hy : ∀ i, IsQuantumState (Y i))
    (hd : 0 < d) (h : fixedBlocks X Y K (q*d) (p*d))
    (c : ℕ) (hc : Exact (fun i => tensorPowerMat (X i) c) K) :
    Exact (fun i => tensorPowerMat (X i) (c+q*(2*d-1)))
      (fun i => rootFamily X Y q p d i ⊗ₖ K i) := by
  have g := fixed_catalyst_kept (fun i => power_state (hx i) q) (fun i => power_state (hy i) p)
    hd (repeated_block h)
  rw [Nat.add_comm c]
  exact exact_trans (powers_pair X (q*(2*d-1)) c).1
    (exact_trans (exact_kron (repeated_system X q (2*d-1)).1 hc) g)

theorem fixed_root_support
    (hx : ∀ i j, LinearMap.range (X i).mulVecLin = LinearMap.range (X j).mulVecLin)
    (hy : ∀ i j, LinearMap.range (Y i).mulVecLin = LinearMap.range (Y j).mulVecLin)
    (hk : ∀ i j, LinearMap.range (K i).mulVecLin = LinearMap.range (K j).mulVecLin)
    (q p d : ℕ) (i j : T) :
    LinearMap.range (rootFamily X Y q p d i ⊗ₖ K i).mulVecLin =
      LinearMap.range (rootFamily X Y q p d j ⊗ₖ K j).mulVecLin :=
  product_same_range
    (fixed_catalyst_common_support (power_range hx q) (power_range hy p) d d) hk i j

theorem fixed_catalyst_root (hx : ∀ i, IsQuantumState (X i)) (hy : ∀ i, IsQuantumState (Y i))
    (hk : ∀ i, IsQuantumState (K i)) (hd : 0 < d) (h : fixedBlocks X Y K (q*d) (p*d)) :
    (∀ i, IsQuantumState (rootFamily X Y q p d i ⊗ₖ K i)) ∧
    fixedBlocks X Y (fun i => rootFamily X Y q p d i ⊗ₖ K i) q p ∧
    (fixedBlocks Y X K (p*d) (q*d) →
      fixedBlocks Y X (fun i => rootFamily X Y q p d i ⊗ₖ K i) p q) ∧
    (∀ c : ℕ, Exact (fun i => tensorPowerMat (X i) c) K →
      Exact (fun i => tensorPowerMat (X i) (c+q*(2*d-1)))
        (fun i => rootFamily X Y q p d i ⊗ₖ K i)) ∧
    ((∀ i j, LinearMap.range (X i).mulVecLin = LinearMap.range (X j).mulVecLin) →
      (∀ i j, LinearMap.range (Y i).mulVecLin = LinearMap.range (Y j).mulVecLin) →
      (∀ i j, LinearMap.range (K i).mulVecLin = LinearMap.range (K j).mulVecLin) →
      ∀ i j, LinearMap.range (rootFamily X Y q p d i ⊗ₖ K i).mulVecLin =
        LinearMap.range (rootFamily X Y q p d j ⊗ₖ K j).mulVecLin) := by
  have x := fun i => power_state (hx i) q
  have y := fun i => power_state (hy i) p
  exact ⟨fun i => product_state (fixed_catalyst_state x y hd d i) (hk i),
    remove_one (fixed_catalyst_aux_forward x y hd (repeated_block h) 1 1 le_rfl),
    fun g => remove_one (fixed_catalyst_aux_reverse x y hd (repeated_block g) 1 1 le_rfl),
    fixed_root_prepared hx hy hd h, fun u v w => fixed_root_support u v w q p d⟩

end FixedCatalystBridge
