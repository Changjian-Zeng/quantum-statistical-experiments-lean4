import FaithfulReturn
import RowCancellation
import LetterRows
import QuantumCommon.Positive

noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory QCert
open scoped MatrixOrder ComplexOrder Kronecker

theorem plain_identical {I J ι : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    {X : ι → Sq I} {Y : ι → Sq J} (hx : ∀ i, IsQuantumState (X i))
    (hy : ∀ i, IsQuantumState (Y i)) {n m : ℕ} (hm : 0 < m)
    (h : plainBlocks X Y n m) {i j : ι} (e : X i = X j) : Y i = Y j := by
  have s := plain_stable X Y (fun i => (hx i).2) (fun i => (hy i).2)
  obtain ⟨Φ,f⟩ := (plain_one_iff X Y n).mp (s.down h hm)
  dsimp only at f
  rw [← f i,← f j,e]

variable {h a b : ℕ} {X : Fin h → Sq (Fin a)} {Y : Fin h → Sq (Fin b)}

/-- Choosing the auxiliary row once per distinct input preserves the
original exact channel and allows a fixed preparation from the input. -/
theorem faithful_return_prepared (hx : ∀ i, IsQuantumState (X i))
    (hy : ∀ i, IsQuantumState (Y i)) (hr : FaithfulReturn X Y) :
    ∃ c : ℕ, ∃ K : Fin h → Sq (Fin c), FaithfulAux K ∧ Prepared X K ∧
      Exact (fun i => X i ⊗ₖ K i) (fun i => Y i ⊗ₖ K i) := by
  obtain ⟨c,K,hk,g⟩ := hr
  have eq : ∀ i j, X i = X j → Y i = Y j :=
    fun _ _ => row_faithful_cancel hx hy hk.2 g
  let select := fun z : Set.range X => Classical.choose z.property
  let pick := fun i => select ⟨X i,Set.mem_range_self i⟩
  have same (i) : X (pick i) = X i := Classical.choose_spec (Set.mem_range_self (f:=X) i)
  have agree (i j) (e : X i = X j) : pick i = pick j :=
    congrArg select (Subtype.ext e)
  let K' := fun i => K (pick i)
  have pos : ∀ i, IsFaithfulState (K' i) := fun i => hk.2 (pick i)
  let _ : Nonempty (Fin c) := Fin.pos_iff_nonempty.mp hk.1
  refine ⟨c,K',⟨hk.1,pos⟩,faithful_preparation hx pos
    (fun i j e => congrArg K (agree i j e)),?_⟩
  obtain ⟨Φ,f⟩ := g
  refine ⟨Φ,fun i => ?_⟩
  have u := f (pick i)
  dsimp only at u
  rw [same i,eq _ _ (same i)] at u
  exact u

theorem faithful_return_blocks (hx : ∀ i, IsQuantumState (X i))
    (hy : ∀ i, IsQuantumState (Y i)) (hr : FaithfulReturn X Y) :
    ∃ t : ℕ, 0 < t ∧ ∀ n : ℕ, plainBlocks X Y (n+t) n := by
  obtain ⟨_,_,hk,p,g⟩ := faithful_return_prepared hx hy hr
  exact prepared_return_blocks hx hy (fun i => (hk.2 i).isQuantumState) p g

theorem faithful_return_bound (hx : ∀ i, IsQuantumState (X i))
    (hy : ∀ i, IsQuantumState (Y i)) (hr : FaithfulReturn X Y)
    {u : ℝ} (hu : u ∈ upperBounds (blockSlopes (plainBlocks X Y))) : 1 ≤ u := by
  obtain ⟨_,_,hk,p,g⟩ := faithful_return_prepared hx hy hr
  exact prepared_return_bound hx hy (fun i => (hk.2 i).isQuantumState) p g hu

end QuantumCommon
