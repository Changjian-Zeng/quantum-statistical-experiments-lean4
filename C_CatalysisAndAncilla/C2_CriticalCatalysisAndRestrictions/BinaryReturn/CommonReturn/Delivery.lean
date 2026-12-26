import CommonReturn.Absorb
import CommonReturn.Cyclic
import CommonReturn.Strict

noncomputable section
namespace CommonReturn
open Real LatticeReturn AuxiliaryRadius QuantumCommon FlagCriteria.Radius Filter Topology
open Matrix BlockDiagMemory SymmetricReturn
open scoped Kronecker
variable {C D : Step} {J : ℝ}

theorem ordinary_loss (h : Contact C D J) (hj : 0 < J) :
    ∃ d : ℕ, ∀ᶠ n : ℕ in atTop, plainBlocks C.diagonal D.diagonal n (n-d) := by
  have hu := C.variance_pos 0
  have hv := D.variance_pos 0
  obtain ⟨d,hd⟩ := exists_nat_gt ((log (D.variance 0) - log (C.variance 0))/2/J)
  rw [div_lt_iff₀ hj] at hd
  refine ⟨d,Plain.upper h d ?_⟩
  intro x
  simp only [sub_zero,neg_zero,mul_add]
  have lt : curve (C.variance 0) x < exp ((d:ℝ)*J) * curve (D.variance 0) x := by
    rw [curve,curve,← exp_add,exp_lt_exp]
    have l := div_le_div_of_nonneg_left (sq_nonneg x)
      (show 0 < 2*C.variance 0 by positivity)
      (mul_le_mul_of_nonneg_left h.spread.le (show (0:ℝ) ≤ 2 by norm_num))
    linarith
  exact add_lt_add lt lt

theorem deliver (h : Contact C D J) (hj : 0 < J) {n m : ℕ} (hm : m < n) :
    ∃ (r : ℕ) (K : Register r), PairwiseAux K ∧ fixedBlocks C.diagonal D.diagonal K n m := by
  obtain ⟨d,ev⟩ := ordinary_loss h hj
  obtain ⟨N,hN⟩ := eventually_atTop.mp ev
  let t := N+d+1
  have ht : 0 < t := by unfold t; omega
  have large : N ≤ t*n := (show N ≤ t by unfold t; omega).trans
    (Nat.le_mul_of_pos_right t (by omega))
  have le : t*m ≤ t*n-d := by
    have f := Nat.mul_le_mul_left t (show m+1 ≤ n from hm)
    rw [Nat.mul_add,Nat.mul_one] at f
    have g : d ≤ t := by unfold t; omega
    omega
  have st := plain_stable C.diagonal D.diagonal (fun i => (C.diagonal_state i).2)
    (fun i => (D.diagonal_state i).2)
  exact cyclic_block ht (st.down (hN _ large) le)

theorem optional_iff (h : Contact C D J) (hj : 0 < J) {n : ℕ} (hn : 0 < n) (m : ℕ) :
    (∃ (r : ℕ) (K : Register r), PairwiseAux K ∧ fixedBlocks C.diagonal D.diagonal K n m) ↔
      m < n := by
  refine ⟨?_,deliver h hj⟩
  rintro ⟨r,K,hk,hf⟩
  by_contra! bad
  have st := fixed_stable C.diagonal D.diagonal K (fun i => (C.diagonal_state i).2)
    (fun i => (D.diagonal_state i).2)
  exact strict_drop h hn hk (st.down hf bad)

variable {U : Type} [Fintype U] [DecidableEq U] {T : Fin 2 → Matrix U U ℂ}

theorem joint_drop (h : Contact C D J) (ht : ∀ i, IsQuantumState (T i))
    (ho : ∀ i j, 0 < ((T i * T j).trace).re) {n m r : ℕ} (hn : 0 < n)
    {K : Register r} (hk : PairwiseAux K)
    (hf : fixedBlocks (fun i => C.diagonal i ⊗ₖ T i) (fun i => D.diagonal i ⊗ₖ T i) K n m) :
    m < n := by
  have st := fixed_stable (fun i => C.diagonal i ⊗ₖ T i) (fun i => D.diagonal i ⊗ₖ T i) K
    (fun i => by rw [trace_kronecker,(C.diagonal_state i).2,(ht i).2,mul_one])
    (fun i => by rw [trace_kronecker,(D.diagonal_state i).2,(ht i).2,mul_one])
  by_contra! bad
  obtain ⟨_,L,hl,conv⟩ := absorb ht ho hk (st.down hf bad)
  exact strict_drop h hn hl conv

theorem joint_iff (h : Contact C D J) (hj : 0 < J) (ht : ∀ i, IsQuantumState (T i))
    (ho : ∀ i j, 0 < ((T i * T j).trace).re) {n : ℕ} (hn : 0 < n) (m : ℕ) :
    (∃ (r : ℕ) (K : Register r), PairwiseAux K ∧
      fixedBlocks (fun i => C.diagonal i ⊗ₖ T i) (fun i => D.diagonal i ⊗ₖ T i) K n m) ↔
      m < n := by
  constructor
  · rintro ⟨_,_,hk,hf⟩
    exact joint_drop h ht ho hn hk hf
  intro hm
  obtain ⟨r,K,hk,hf⟩ := deliver h hj hm
  exact ⟨r,K,hk,fixed_tensor T (fun i => (ht i).2) hm.le hf⟩

end CommonReturn
