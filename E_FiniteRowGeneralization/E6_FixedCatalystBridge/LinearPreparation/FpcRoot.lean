import FixedCatalystBridge

namespace LinearPreparation
open Matrix Finset QuantumCommon BlockDiagMemory QCert CriticalBlockStructure CatalyticStructure
open FixedCatalystBridge
open scoped MatrixOrder ComplexOrder Kronecker

variable {a : ℕ} {E : Fin a → Type} [∀ j, Fintype (E j)] [∀ j, DecidableEq (E j)]

theorem root_branch_left (A : ∀ j, Sq (E j)) (j : Fin a) :
    (insertCol (δ := E) j)ᴴ * fiberSum A = A j * (insertCol (δ := E) j)ᴴ := by
  unfold fiberSum
  rw [Matrix.mul_sum, Finset.sum_eq_single j]
  · rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, fiber_gram, Matrix.one_mul]
  · intro k _ h
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, fiber_orthogonal E h.symm,
      Matrix.zero_mul, Matrix.zero_mul]
  · simp

theorem root_branch_le {c : ℂ} (hc : c ≠ 0) {A B : ∀ j, Sq (E j)}
    (h : LinearMap.range (c • fiberSum A).mulVecLin ≤ LinearMap.range (c • fiberSum B).mulVecLin)
    (j : Fin a) : LinearMap.range (A j).mulVecLin ≤ LinearMap.range (B j).mulVecLin := by
  obtain ⟨C,hC⟩ := lift_columns h
  rw [Matrix.smul_mul] at hC
  have e : fiberSum A = fiberSum B * C := smul_right_injective _ hc hC
  let U := insertCol (δ := E) j
  have hA : Uᴴ * fiberSum A = A j * Uᴴ := root_branch_left A j
  have hB : Uᴴ * fiberSum B = B j * Uᴴ := root_branch_left B j
  have hU : Uᴴ * U = 1 := fiber_gram E j
  have f : A j = B j * (Uᴴ * C * U) := by
    calc
      A j = (A j * Uᴴ) * U := by rw [Matrix.mul_assoc, hU, Matrix.mul_one]
      _ = (Uᴴ * fiberSum A) * U := by rw [hA]
      _ = ((Uᴴ * fiberSum B) * C) * U := by rw [e, Matrix.mul_assoc Uᴴ (fiberSum B) C]
      _ = B j * (Uᴴ * C * U) := by rw [hB, Matrix.mul_assoc (B j) Uᴴ C, Matrix.mul_assoc]
  rw [f, mulVecLin_mul]
  exact LinearMap.range_comp_le_range _ _

variable {T I D H : Type} [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D]
    [Fintype H] [DecidableEq H] {X : T → Sq I} {Y : T → Sq D} {K : T → Sq H}
    {q p d : ℕ}

theorem root_image_exact (hx : ∀ i, IsQuantumState (X i)) (he : Exact X Y)
    (hs : JointImage X) : JointImage Y := by
  intro i j
  exact le_antisymm (layer_exact_range hx he (hs i j).le)
    (layer_exact_range hx he (hs j i).le)

theorem root_image_product (hx : ∀ i, IsQuantumState (X i)) (hy : ∀ i, IsQuantumState (Y i)) :
    JointImage (fun i => X i ⊗ₖ Y i) ↔ JointImage X ∧ JointImage Y := by
  have h (i) := product_state (hx i) (hy i)
  exact ⟨fun hs =>
    ⟨root_image_exact h (exact_drop X Y (fun i => (hy i).2)) hs,
      root_image_exact h (mean_drop_left X Y (fun i => (hx i).2)) hs⟩,
    fun hs => product_same_range hs.1 hs.2⟩

theorem root_image_power (hx : ∀ i, IsQuantumState (X i)) (hq : 0 < q)
    (hs : JointImage (fun i => tensorPowerMat (X i) q)) : JointImage X :=
  root_image_exact (fun i => power_state (hx i) q)
    (exact_trans (discard_power X (fun i => (hx i).2) hq) (one_system X).1) hs

theorem root_image_slot (hd : 0 < d)
    (hs : JointImage (fun i => directFamily X Y d d i)) (j : Fin d) :
    JointImage (fun i => tensorPowerMat (X i) j.val ⊗ₖ tensorPowerMat (Y i) (reserve d j)) := by
  have hc : ((1 / (d : ℝ) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (by positivity)
  intro i k
  exact le_antisymm (root_branch_le hc (hs i k).le j) (root_branch_le hc (hs k i).le j)

theorem cycle_common_iff (hx : ∀ i, IsQuantumState (X i)) (hy : ∀ i, IsQuantumState (Y i))
    (hd : 1 < d) :
    JointImage (fun i => directFamily X Y d d i) ↔ JointImage X ∧ JointImage Y := by
  refine ⟨fun h => ?_, fun h => fixed_catalyst_common_support h.1 h.2 d d⟩
  have hd' : 0 < d := by omega
  have slot (j : Fin d) := (root_image_product (fun i => power_state (hx i) j.val)
    (fun i => power_state (hy i) (reserve d j))).mp (root_image_slot hd' h j)
  let z : Fin d := ⟨0,hd'⟩
  have hres : 0 < reserve d z := by
    unfold reserve
    rw [Nat.mul_div_cancel _ hd', Nat.mul_div_cancel _ hd']
    show 0 < d - 1 - 0
    omega
  exact ⟨root_image_power hx (q := 1) one_pos (slot ⟨1,hd⟩).1,
    root_image_power hy hres (slot z).2⟩

theorem root_common_iff (hx : ∀ i, IsQuantumState (X i)) (hy : ∀ i, IsQuantumState (Y i))
    (hq : 0 < q) (hp : 0 < p) (hd : 1 < d) :
    JointImage (fun i => rootFamily X Y q p d i) ↔ JointImage X ∧ JointImage Y := by
  have h := cycle_common_iff (fun i => power_state (hx i) q)
    (fun i => power_state (hy i) p) hd
  exact h.trans ⟨fun g => ⟨root_image_power hx hq g.1,root_image_power hy hp g.2⟩,
    fun g => ⟨power_range g.1 q,power_range g.2 p⟩⟩

theorem root_tensor_common_iff (hx : ∀ i, IsQuantumState (X i)) (hy : ∀ i, IsQuantumState (Y i))
    (hk : ∀ i, IsQuantumState (K i)) (hq : 0 < q) (hp : 0 < p) (hd : 1 < d) :
    JointImage (fun i => rootFamily X Y q p d i ⊗ₖ K i) ↔
      JointImage X ∧ JointImage Y ∧ JointImage K := by
  have hu (i) : IsQuantumState (rootFamily X Y q p d i) :=
    fixed_catalyst_state (fun u => power_state (hx u) q) (fun u => power_state (hy u) p)
      (by omega) d i
  constructor
  · intro h
    obtain ⟨he,hk'⟩ := (root_image_product hu hk).mp h
    obtain ⟨hx',hy'⟩ := (root_common_iff hx hy hq hp hd).mp he
    exact ⟨hx',hy',hk'⟩
  · rintro ⟨hx',hy',hk'⟩
    exact fixed_root_support hx' hy' hk' q p d

end LinearPreparation
