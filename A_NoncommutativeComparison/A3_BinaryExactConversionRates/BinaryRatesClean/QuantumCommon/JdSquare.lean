import QuantumCommon.JdThreshold
import QuantumCommon.JdCompress
noncomputable section
namespace QuantumCommon
open Matrix QCert BlockDiagMemory Real
open scoped ComplexOrder Kronecker
set_option maxHeartbeats 1600000
variable {I G U V : Type} [Fintype I] [DecidableEq I] [Fintype G] [DecidableEq G]
    [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V]
    {Z : Fin 2 → Sq I} {Y : Fin 2 → Sq G} {R : Fin 2 → Sq U}
    {W : Fin 2 → Sq V} {m n k i h u P M : ℕ}

/-- A subsequence of squares is enough. The same ray appears in both premises.
The length of the packet need not be uniform in the square or the ratio. -/
theorem jdSquare_rate [Nonempty U] {z : Fin 2 → U → ℂ}
    {a D E F r : ℝ} {N : ℕ}
    (hx : ∀ i, IsQuantumState (Z i)) (hy : ∀ i, IsQuantumState (Y i))
    (hz : ∀ i, star (z i) ⬝ᵥ z i = 1)
    (ha : 0 < a) (h : Exact Z (ternary (exp (-a)) (exp (-a))))
    (hF : 0 ≤ F) (hr : 0 ≤ r) (ht : r*(a*N+D) < a*N)
    (hc : ∀ m : ℕ, ∃ q : ℕ, m ≤ q ∧ ∃ L : ℝ, 0 ≤ L ∧
      log (1+L) ≤ (q:ℝ)^2*D+q*E+F ∧ JdCompressed Z Y z (q^2*N) (q^2*N) L ∧
        ∀ n : ℕ, q^2*N < n → JdSupply Z (fun i => vecProj (z i)) Y n (q^2*N)) :
    EventuallyFloor (plainBlocks Z Y) r := by
  obtain ⟨m,hm⟩ := exists_nat_gt (r*(E+F+2*a)/(a*N-r*(a*N+D)))
  obtain ⟨q,hq,L,hl,hL,hw,hs⟩ := hc (m+1)
  have hg := (div_lt_iff₀ (sub_pos.mpr ht)).mp
    (hm.trans (Nat.cast_lt.mpr (show m < q by omega)))
  have he := jdThreshold (N := N) ha hF hl hr (by omega : 0 < q) hg hL
  let j := ⌈log (1+L)/a⌉₊ + 1
  have hj : log (1+L)/a ≤ (j:ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr (Nat.le_succ _))
  exact jdCompressed_rate hx hy hz hl hw ha h hj le_rfl
    (hs _ (by unfold j; omega)) (by unfold j; omega) hr he

/-- A fixed startup factor and an exponential in the square root
do not change the strict threshold. -/
theorem jdFourth_rate [Nonempty U] {z : Fin 2 → U → ℂ}
    {a c L K r : ℝ} {N d : ℕ}
    (hx : ∀ i, IsQuantumState (Z i)) (hy : ∀ i, IsQuantumState (Y i))
    (hz : ∀ i, star (z i) ⬝ᵥ z i = 1)
    (ha : 0 < a) (h : Exact Z (ternary (exp (-a)) (exp (-a))))
    (hl : 1 ≤ L) (hc : 1 ≤ c) (hk : 1 ≤ K) (hr : 0 ≤ r)
    (ht : r*(a*N+log c) < a*N)
    (hw : ∀ m : ℕ, ∃ l : ℕ, m ≤ l ∧
      JdCompressed Z Y z (4^l*N) (4^l*N) (L*c^(4^l)*K^(2*d*2^l)) ∧
        ∀ n : ℕ, 4^l*N < n → JdSupply Z (fun i => vecProj (z i)) Y n (4^l*N)) :
    EventuallyFloor (plainBlocks Z Y) r := by
  refine jdSquare_rate (E := 2*d*log K) (F := log (2*L)) hx hy hz ha h
    (log_nonneg (by linarith)) hr ht ?_
  intro m
  obtain ⟨l,hlm,he,hp⟩ := hw m
  have heq : (2^l : ℕ)^2 = 4^l := by rw [← pow_mul,mul_comm,pow_mul]; norm_num
  refine ⟨2^l,le_trans hlm (Nat.lt_two_pow_self).le,
    L*c^((2^l : ℕ)^2)*K^(2*d*2^l),by positivity,jdOverhead _ _ hl hc hk,?_⟩
  rw [heq]
  exact ⟨he,hp⟩

end QuantumCommon
