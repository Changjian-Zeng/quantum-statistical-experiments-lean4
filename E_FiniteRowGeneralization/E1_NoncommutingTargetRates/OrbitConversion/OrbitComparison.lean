import OrbitObstructions
import OrbitEquations
import AnchorRate

noncomputable section
namespace QuantumCommon
open Matrix QCert BlockDiagMemory Filter Topology CatalystCenterPetz
open scoped MatrixOrder ComplexOrder Kronecker ENNReal

variable {ι I J G : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    {X : ι → Sq I} {Y : ι → Sq J} {τ : Sq I} {σ : Sq J}

theorem reduced_relation (X : ι → Sq I) (Y : ι → Sq J) :
    plainBlocks X Y = reducedBlocks X Y :=
  funext fun n => funext fun m => propext (plain_iff_reduced X Y n m)

theorem reduced_floor_rate (hx : ∀ i, IsQuantumState (X i))
    (hy : ∀ i, IsQuantumState (Y i)) (a : ℕ) {b : ℕ} (hb : 0 < b) :
    EventuallyFloor (plainBlocks X Y) ((a:ℝ)/b) ↔
    ∃ n : ℕ, 0 < n ∧ (∀ j < b, reducedBlocks X Y (n*b+j) (n*a+a*j/b)) ∧
      reducedBlocks X Y ((n+1)*b) ((n+1)*a) := by
  rw [eventual_ratio_iff_consecutive
    (plain_stable X Y (fun i => (hx i).2) (fun i => (hy i).2)) a hb,reduced_relation X Y]

theorem reduced_exact_rate (hx : ∀ i, IsQuantumState (X i))
    (hy : ∀ i, IsQuantumState (Y i)) :
    asymptoticRateOf (plainBlocks X Y) =
      sSup (ENNReal.ofReal '' blockSlopes (reducedBlocks X Y)) := by
  rw [rate_eq_blocks (plain_stable X Y (fun i => (hx i).2) (fun i => (hy i).2)),
    reduced_relation X Y]

variable [Fintype ι]

theorem reduced_alternative [Nonempty I] (hx : ∀ i, IsQuantumState (X i))
    (hy : ∀ i, IsQuantumState (Y i)) (n m : ℕ) :
    (plainBlocks X Y n m ↔ reducedBlocks X Y n m) ∧
    (¬ plainBlocks X Y n m ↔ rejectedBlocks X Y n m) :=
  ⟨plain_iff_reduced X Y n m,failed_iff_rejected hx hy n m⟩

theorem fixed_no_obstruction [Nonempty I] [Fintype G] [Nonempty G] [DecidableEq G]
    {K : ι → Sq G} (hx : ∀ i, IsQuantumState (X i))
    (hy : ∀ i, IsQuantumState (Y i)) (hk : ∀ i, IsQuantumState (K i)) (n m : ℕ) :
    fixedBlocks X Y K n m ↔ ¬ ∃ D H,
      ChoiObstruction (fun i => tensorPowerMat (X i) n ⊗ₖ K i)
        (fun i => tensorPowerMat (Y i) m ⊗ₖ K i) D H :=
  exact_iff_no_obstruction
    (fun i => ((tensorPowerMat_isQuantumState (hx i) n).1.kronecker (hk i).1).isHermitian)
    (fun i => ((tensorPowerMat_isQuantumState (hy i) m).1.kronecker (hk i).1).isHermitian)

theorem reduced_nearby [Nonempty ι] [Nonempty J] (hx : ∀ i, IsQuantumState (X i))
    (hy : ∀ i, IsQuantumState (Y i)) (hτ : IsFaithfulState τ) (hσ : IsFaithfulState σ) :
    1 ≤ freeRate X Y ↔ ∀ b : Set.Ioo (0:ℝ) 1, ∃ t : Set.Ioo (0:ℝ) 1,
      ∃ n, 0 < n ∧ reducedBlocks (mixedRows X τ t) (mixedRows Y σ b) n (n+1) := by
  rw [← weak_iff_free_rate hx hy,weak_iff_steps hx hy hτ hσ]
  simp only [plain_iff_reduced]

theorem reduced_anchor (hx : ∀ i, IsQuantumState (X i))
    (hy : ∀ i, IsQuantumState (Y i)) (j : ι)
    (hs : ∀ i, LinearMap.range (Y i).mulVecLin ≤ LinearMap.range (Y j).mulVecLin) :
    anchorRate X Y j = ⨅ t : Set.Ioo (0:ℝ) 1,
      sSup (ENNReal.ofReal '' blockSlopes (reducedBlocks X (resetRows Y j t))) := by
  rw [(anchor_rate_line hx hy j hs).1,(anchor_rate_line hx hy j hs).2]
  apply iInf_congr
  exact fun t => reduced_exact_rate hx (fun i => mixture_state (hy i) (hy j) t.2)

theorem reduced_anchor_steps {h a b : ℕ} {A : Fin h → Sq (Fin a)} {B : Fin h → Sq (Fin b)}
    (ha : ∀ i, IsQuantumState (A i)) (hb : ∀ i, IsQuantumState (B i)) (j : Fin h)
    (hs : ∀ i, LinearMap.range (B i).mulVecLin ≤ LinearMap.range (B j).mulVecLin) :
    NearbyBlocks B j (JointReturn A) ↔ ∀ t ∈ Set.Ioo (0:ℝ) 1,
      ∃ n, 0 < n ∧ reducedBlocks A (resetRows B j t) n (n+1) := by
  obtain ⟨u,v,_⟩ := anchor_comparison ha hb j hs
  rw [← v,u]
  refine forall_congr' fun t => forall_congr' fun ht => ?_
  have hB (i) : IsQuantumState (resetRows B j t i) := mixture_state (hb i) (hb j) ht
  rw [strict_gain_one_step ha hB,reduced_relation A (resetRows B j t)]

end QuantumCommon
