import QuantumCommon.FcOneEmpty
import QuantumCommon.FcLimit

noncomputable section
namespace QuantumCommon
open Matrix QCert BlockDiagMemory Real Set Filter Topology
open scoped ComplexOrder MatrixOrder Kronecker
set_option maxHeartbeats 1800000

variable {I G U : Type} [Fintype I] [DecidableEq I] [Fintype G] [DecidableEq G]
  [Fintype U] [DecidableEq U] {X : Fin 2 → Sq I} {Y : Fin 2 → Sq G}
  {a b t : ℝ} {n m j : ℕ} {J : Finset (Fin 2)}

/-- Minimum extra source length for the target on a fixed ray.
Its use as a minimum requires feasibility. -/
def fcExtra (X : Fin 2 → Sq I) (Y : Fin 2 → Sq G) (n m k : ℕ) : ℕ :=
  sInf {l : ℕ | plainBlocks X Y (k*n+l) (k*m)}

def fcExtraLimit (X : Fin 2 → Sq I) (Y : Fin 2 → Sq G) (n m : ℕ) : ℝ :=
  sInf ((fun k : ℕ => (fcExtra X Y n m k : ℝ) / k) '' Ici 1)

theorem fcExtra_min (hx : ∀ i, IsQuantumState (X i)) (hy : ∀ i, IsQuantumState (Y i))
    (h : ∃ l : ℕ, plainBlocks X Y (n+l) m) (k : ℕ) :
    IsLeast {l : ℕ | plainBlocks X Y (k*n+l) (k*m)} (fcExtra X Y n m k) := by
  obtain ⟨l,hl⟩ := h
  have hs := plain_stable X Y (fun i => (hx i).2) (fun i => (hy i).2)
  have hk := repeat_block hs hl k
  rw [Nat.mul_comm (n+l),Nat.mul_add,Nat.mul_comm m] at hk
  exact ⟨Nat.sInf_mem ⟨k*l,hk⟩,fun _ hg => Nat.sInf_le hg⟩

theorem fcExtra_subadditive (hx : ∀ i, IsQuantumState (X i)) (hy : ∀ i, IsQuantumState (Y i))
    (h : ∃ l : ℕ, plainBlocks X Y (n+l) m) :
    Subadditive (fun k : ℕ => (fcExtra X Y n m k : ℝ)) := by
  intro k l
  have hs := plain_stable X Y (fun i => (hx i).2) (fun i => (hy i).2)
  have hk : plainBlocks X Y (k*n+fcExtra X Y n m k) (k*m) := (fcExtra_min hx hy h k).1
  have hl : plainBlocks X Y (l*n+fcExtra X Y n m l) (l*m) := (fcExtra_min hx hy h l).1
  rw [← Nat.cast_add, Nat.cast_le]
  apply (fcExtra_min hx hy h _).2
  change plainBlocks X Y _ _
  rw [Nat.add_mul, Nat.add_mul, add_add_add_comm]
  exact hs.add hk hl

/-- Operational limit of the minimum extra input per repetition. -/
theorem fcExtra_spec (hx : ∀ i, IsQuantumState (X i)) (hy : ∀ i, IsQuantumState (Y i))
    (h : ∃ l : ℕ, plainBlocks X Y (n+l) m) :
    Tendsto (fun k : ℕ => (fcExtra X Y n m k : ℝ) / k) atTop (𝓝 (fcExtraLimit X Y n m)) ∧
    0 ≤ fcExtraLimit X Y n m ∧
    ∀ k : ℕ, 0 < k → fcExtraLimit X Y n m ≤ (fcExtra X Y n m k : ℝ) / k := by
  have hu := fcExtra_subadditive hx hy h
  have hl (k : ℕ) : 0 ≤ (fcExtra X Y n m k : ℝ) / k := by positivity
  have hb : BddBelow (Set.range fun k : ℕ => (fcExtra X Y n m k : ℝ) / k) := by
    exact ⟨0,by rintro _ ⟨k,rfl⟩; exact hl k⟩
  have he : hu.lim = fcExtraLimit X Y n m := by rw [Subadditive.lim,fcExtraLimit]
  rw [← he]
  exact ⟨hu.tendsto_lim hb,ge_of_tendsto (hu.tendsto_lim hb) (Eventually.of_forall hl),
    fun _ hn => hu.lim_le_div hb hn.ne'⟩

theorem fcExtra_feasible (hy : ∀ i, IsQuantumState (Y i)) (hs : FcSampleBounds X J)
    (h : ∃ t, FcAt (fcBlock X n) (fcBlock Y m) J t) :
    ∃ l : ℕ, plainBlocks X Y (n+l) m := by
  obtain ⟨_,_,_,_,hb⟩ := hs
  obtain ⟨l,hl,_,_⟩ := (hb Y hy n m).mp h
  exact ⟨l,hl.1⟩

end QuantumCommon
