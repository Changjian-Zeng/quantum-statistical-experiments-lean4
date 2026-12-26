import QuantumCommon.BinWindow
import QuantumCommon.BinPowerFloor
import QuantumCommon.BinRate

noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory QCert
open scoped Kronecker ComplexOrder
set_option maxHeartbeats 2100000

variable {I G : Type} [Fintype I] [DecidableEq I] [Fintype G] [DecidableEq G]
  {X : Fin 2 → Sq I} {Y : Fin 2 → Sq G} {n m K N : ℕ} {c : ℝ}

variable {H D : Type} [Fintype H] [DecidableEq H] [Fintype D] [DecidableEq D]
  {A : Fin 2 → Sq H} {B : Fin 2 → Sq D}

def BinFixedTest (A : Fin 2 → Sq H) (B : Fin 2 → Sq D) (L n m : ℕ) : Prop :=
  BinDirect (fun i => tensorPowerMat (A i) n) (fun i => tensorPowerMat (B i) m)
    (L*(n+m)+3) 5

theorem binFixed_bounds (ha : (A 0).PosDef) (hb : (B 0).PosDef)
    (ht : (A 0).trace = 1) :
    ∃ L : ℕ, ∀ n m, plainBlocks A B n m → BinFixedTest A B L n m := by
  obtain ⟨L,hL⟩ := binPower_common ha hb
  refine ⟨L, fun n m h => ?_⟩
  obtain ⟨hs,hr⟩ := hL n m
  refine binWindow_direct (A := fun i => tensorPowerMat (A i) n)
    (B := fun i => tensorPowerMat (B i) m) (tensorPowerMat_posDef ha n)
    (tensorPowerMat_posDef hb m) ?_ h (t := ((2:ℝ)^(L*(n+m)))⁻¹) (by positivity) hs hr (L*(n+m)+2) ?_
  · rw [tensorPowerMat_trace, ht, one_pow]
  · rw [pow_add, div_inv_eq_mul]
    exact le_of_eq (by ring)

def binFixedSlopes (A : Fin 2 → Sq H) (B : Fin 2 → Sq D) (L j : ℕ) : Set ℝ :=
  {v | ∃ (n m : ℕ), 0 < n ∧ BinFixedTest A B L n m ∧ v = (m:ℝ) / ((n+j : ℕ) : ℝ)}

theorem binFixed_screen (ha : ∀ i, IsQuantumState (A i))
    (hb : ∀ i, IsQuantumState (B i)) (p : Exact X A) (u : Exact A X)
    (s : Exact Y B) (v : Exact B Y) (L : ℕ) :
    binFixedSlopes A B L (binFlagCount 5 (binFailure X)) ⊆ binSlopes X Y 5 := by
  rintro _ ⟨n,m,hn,h,rfl⟩
  exact ⟨n,m,L*(n+m)+3,hn,⟨(Fin n → H),(Fin m → D),inferInstanceAs (Fintype (Fin n → H)),
    inferInstanceAs (DecidableEq (Fin n → H)),inferInstanceAs (Fintype (Fin m → D)),
    inferInstanceAs (DecidableEq (Fin m → D)),fun i => tensorPowerMat (A i) n,
    fun i => tensorPowerMat (B i) m,tensorPowerMat_isQuantumState (ha 0) n,
    tensorPowerMat_isQuantumState (hb 0) m,exact_power p n,exact_power u n,
    exact_power s m,exact_power v m,h⟩,rfl⟩

/-- A single choice of coordinates and a single linear width bound work for
the entire open rate region. Neither change of coordinates depends on n,m. -/
theorem binFixed_uniform (hx : ∀ i, IsQuantumState (X i)) (hy : ∀ i, IsQuantumState (Y i))
    (hs : LinearMap.range (X 1).mulVecLin < LinearMap.range (X 0).mulVecLin)
    (ht : LinearMap.range (Y 1).mulVecLin ≤ LinearMap.range (Y 0).mulVecLin)
    (ha : ∀ i, IsQuantumState (A i)) (hb : ∀ i, IsQuantumState (B i))
    (fa : (A 0).PosDef) (fb : (B 0).PosDef)
    (p : Exact X A) (u : Exact A X) (s : Exact Y B) (v : Exact B Y) :
    ∃ L : ℕ, (∀ n m, plainBlocks X Y n m → BinFixedTest A B L n m) ∧
      ∀ r : ℝ, 0 ≤ r →
      ((∃ x ∈ blockSlopes (plainBlocks X Y), r < x) ↔
        ∃ x ∈ binFixedSlopes A B L (binFlagCount 5 (binFailure X)), r < x) := by
  obtain ⟨L,hL⟩ := binFixed_bounds fa fb (ha 0).2
  rw [mean_plain_rebase u p v s] at hL
  refine ⟨L,hL,fun r hr => ⟨?_,?_⟩⟩
  · rintro ⟨_,⟨n,m,hn,h,rfl⟩,hv⟩
    obtain ⟨k,hk,he⟩ := binRatioCopies (binFlagCount 5 (binFailure X)) hn hr hv
    have st := plain_stable X Y (fun i => (hx i).2) (fun i => (hy i).2)
    exact ⟨_,⟨n*k,m*k,mul_pos hn hk,hL _ _ (repeat_block st h k),rfl⟩,he⟩
  · rintro ⟨x,hx',hl⟩
    exact (binRate_strict hx hy hs ht (by norm_num : (4:ℝ)<5) hr).mpr
      ⟨x,binFixed_screen ha hb p u s v L hx',hl⟩

end QuantumCommon
