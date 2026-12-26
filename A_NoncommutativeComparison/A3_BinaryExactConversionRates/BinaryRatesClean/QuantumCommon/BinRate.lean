import QuantumCommon.BinBack
import QuantumCommon.BinRebase

noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory QCert
open scoped Kronecker ComplexOrder
set_option maxHeartbeats 2100000

variable {I G : Type} [Fintype I] [DecidableEq I] [Fintype G] [DecidableEq G]
  {X : Fin 2 → Sq I} {Y : Fin 2 → Sq G} {n m K N : ℕ} {c : ℝ}

/-- A test on an arbitrary pair of equivalent presentations of the blocks.
Both directions of both changes of coordinates are required. -/
def BinCriterion (X : Fin 2 → Sq I) (Y : Fin 2 → Sq G) (n m K : ℕ) (c : ℝ) : Prop :=
  ∃ (H D : Type) (_ : Fintype H) (_ : DecidableEq H) (_ : Fintype D) (_ : DecidableEq D)
      (A : Fin 2 → Sq H) (B : Fin 2 → Sq D),
    IsQuantumState (A 0) ∧ IsQuantumState (B 0) ∧
    Exact (fun i => tensorPowerMat (X i) n) A ∧ Exact A (fun i => tensorPowerMat (X i) n) ∧
    Exact (fun i => tensorPowerMat (Y i) m) B ∧ Exact B (fun i => tensorPowerMat (Y i) m) ∧
    BinDirect A B K c

theorem binCriterion_of_block (hx : ∀ i, IsQuantumState (X i))
    (hy : ∀ i, IsQuantumState (Y i))
    (hs : LinearMap.range (X 1).mulVecLin ≤ LinearMap.range (X 0).mulVecLin)
    (ht : LinearMap.range (Y 1).mulVecLin ≤ LinearMap.range (Y 0).mulVecLin)
    (hc : 4 < c) (h : plainBlocks X Y n m) :
    ∃ K, BinCriterion X Y n m K c := by
  obtain ⟨H,f,d,A,ha,va,pa,ra⟩ := binRebase hx hs n
  obtain ⟨D,g,e,B,hb,vb,pb,rb⟩ := binRebase hy ht m
  obtain ⟨K,hk⟩ := binDirect_of_exact ha hb (exact_trans ra (exact_trans h pb)) hc
  exact ⟨K,H,D,f,d,g,e,A,B,va 0,vb 0,pa,ra,pb,rb,hk⟩

theorem binCriterion_delivery (hx : ∀ i, IsQuantumState (X i))
    (hy : ∀ i, IsQuantumState (Y i)) (hu : binFailure X < 1)
    (hc : 1 ≤ c) (h : BinCriterion X Y n m K c) : BinOutput X Y n m K c := by
  obtain ⟨H,D,f,d,g,e,A,B,ha,hb,pre,_,_,post,hk⟩ := h
  obtain ⟨w⟩ := binDirect_witness ha hb hc pre post hk
  exact binWitness_delivery hx hy hu w

def binSlopes (X : Fin 2 → Sq I) (Y : Fin 2 → Sq G) (c : ℝ) : Set ℝ :=
  {v | ∃ (n m K : ℕ), 0 < n ∧ BinCriterion X Y n m K c ∧
    v = (m:ℝ) / ((n + binFlagCount c (binFailure X) : ℕ) : ℝ)}

lemma binRatioCopies {r : ℝ} (p : ℕ) (hn : 0 < n) (hr : 0 ≤ r)
    (hlt : r < (m:ℝ) / n) :
    ∃ k : ℕ, 0 < k ∧ r < (↑(m*k) : ℝ) / ↑(n*k+p) := by
  have hd : 0 < (m:ℝ) - r*n := sub_pos.mpr ((lt_div_iff₀ (by positivity)).mp hlt)
  obtain ⟨k,hk⟩ := exists_nat_gt (r*p / ((m:ℝ) - r*n))
  have hpos : 0 < k := by
    have : (0:ℝ) < k := lt_of_le_of_lt (by positivity) hk
    exact_mod_cast this
  refine ⟨k,hpos,?_⟩
  rw [lt_div_iff₀ (by positivity)]
  push_cast
  linarith only [(div_lt_iff₀ hd).mp hk]

theorem binRate_strict (hx : ∀ i, IsQuantumState (X i))
    (hy : ∀ i, IsQuantumState (Y i))
    (hs : LinearMap.range (X 1).mulVecLin < LinearMap.range (X 0).mulVecLin)
    (ht : LinearMap.range (Y 1).mulVecLin ≤ LinearMap.range (Y 0).mulVecLin)
    (hc : 4 < c) {r : ℝ} (hr : 0 ≤ r) :
    (∃ v ∈ blockSlopes (plainBlocks X Y), r < v) ↔
    (∃ v ∈ binSlopes X Y c, r < v) := by
  have tx : ∀ i, (X i).trace = 1 := fun i => (hx i).2
  have ty : ∀ i, (Y i).trace = 1 := fun i => (hy i).2
  constructor
  · rintro ⟨_,⟨n,m,hn,h,rfl⟩,hv⟩
    obtain ⟨k,hk,he⟩ := binRatioCopies (binFlagCount c (binFailure X)) hn hr hv
    obtain ⟨K,test⟩ := binCriterion_of_block hx hy hs.le ht hc
      (repeat_block (plain_stable X Y tx ty) h k)
    exact ⟨_,⟨n*k,m*k,K,mul_pos hn hk,test,rfl⟩,he⟩
  · rintro ⟨_,⟨n,m,K,hn,h,rfl⟩,hv⟩
    have hu : binFailure X < 1 := binMiss_lt (hx 0) hs.not_ge
    have d := binCriterion_delivery hx hy hu (by linarith : 1 ≤ c) h
    unfold BinOutput at d
    let p := binStartCount (binLength K) (binFailure X)
    let b := n + binFlagCount c (binFailure X)
    have hb : 0 < b := by unfold b; omega
    obtain ⟨k,hk,he⟩ := binRatioCopies p hb hr hv
    have hstep : plainBlocks X Y (p+b*k) (m*k) :=
      binRepeat_fill (C := binPair (binLength K)) tx ty (fun i => (binStart_states _ i).2) d.start d.step k _ le_rfl
    rw [Nat.add_comm] at hstep
    exact ⟨_,⟨b*k+p,m*k,by positivity,hstep,rfl⟩,he⟩

end QuantumCommon
