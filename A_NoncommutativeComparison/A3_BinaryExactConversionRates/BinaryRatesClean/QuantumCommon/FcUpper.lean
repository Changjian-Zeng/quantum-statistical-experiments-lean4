import QuantumCommon.FcLower

noncomputable section
namespace QuantumCommon
open Matrix QCert BlockDiagMemory Set Filter Topology Real
open scoped ComplexOrder MatrixOrder Kronecker
set_option maxHeartbeats 1800000

variable {I G U V : Type} [Fintype I] [DecidableEq I] [Fintype G] [DecidableEq G]
  [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V]
  {X : Fin 2 → Sq I} {Y : Fin 2 → Sq G} {Z : Fin 2 → Sq U}
  {p r : Fin 2 → ℝ} {s t : ℝ} {J : Finset (Fin 2)} {n k : ℕ}

theorem fcRate_upper (hx : ∀ i, IsQuantumState (X i)) (hy : ∀ i, IsQuantumState (Y i))
    (h : ∃ t, FcAt X Y J t) {b : ℝ} (hb : 0 < b)
    (hs : ∀ m k : ℕ, plainBlocks X Y (m+k) m → fcBlockCost X Y J m / b ≤ k)
    (hd : 0 < fcLimit X Y J) :
    b / (b + fcLimit X Y J) ∈ upperBounds (blockSlopes (plainBlocks X Y)) := by
  rintro r ⟨n,m,hn,g,rfl⟩
  have hm : m ≤ n := by
    by_contra! he
    have h' := (plain_stable X Y (fun i => (hx i).2) (fun i => (hy i).2)).down g he.le
    have hf := (fcZero (J := J) (fcBlock_state hx n) (fcBlock_state hy n)).mpr h'
    exact hd.not_ge (by simpa using fcLimit_le hx hy h hn hf)
  by_cases h0 : m = 0
  · rw [h0,Nat.cast_zero,zero_div]
    positivity
  have hpos : 0 < (m:ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero h0)
  have hu := (le_div_iff₀ hpos).mp ((fcLimit_spec hx hy h).2.2 m (Nat.pos_of_ne_zero h0))
  have hv := (div_le_iff₀ hb).mp (hs m (n-m) (by rwa [Nat.add_sub_of_le hm]))
  rw [Nat.cast_sub hm] at hv
  rw [div_le_div_iff₀ (Nat.cast_pos.mpr hn) (by positivity)]
  nlinarith only [hu,hv]

theorem fcRate_bounds (hx : ∀ i, IsQuantumState (X i)) (hy : ∀ i, IsQuantumState (Y i))
    (h : ∃ t, FcAt X Y J t) (hs : FcSampleBounds X J) :
    ∃ a b : ℝ, 0 < a ∧ 0 < b ∧
      (∀ r : ℝ, 0 ≤ r → r < a / (a + fcLimit X Y J) → EventuallyFloor (plainBlocks X Y) r) ∧
      (0 < fcLimit X Y J → b / (b + fcLimit X Y J) ∈ upperBounds (blockSlopes (plainBlocks X Y))) := by
  obtain ⟨a,b,ha,hb,hh⟩ := hs
  have hmin (n : ℕ) := (hh Y hy n n).mp (fcBlock_finite hx hy h n)
  refine ⟨a,b,ha,hb,fun r hr hlt => fcRate_lower hx hy h ha hr ?_ hlt,
    fcRate_upper hx hy h hb ?_⟩
  · intro n
    obtain ⟨k,hk,_,hc⟩ := hmin n
    exact ⟨k,hk.1,hc⟩
  · intro m k hg
    obtain ⟨j,hj,hu,_⟩ := hmin m
    exact hu.trans (Nat.cast_le.mpr (hj.2 hg))

theorem fcRate_iff (hx : ∀ i, IsQuantumState (X i)) (hy : ∀ i, IsQuantumState (Y i))
    (h : ∃ t, FcAt X Y J t) (hs : FcSampleBounds X J) :
    FcAtLeastOne X Y ↔ fcLimit X Y J = 0 := by
  obtain ⟨a,b,ha,hb,hl,hu⟩ := fcRate_bounds hx hy h hs
  constructor
  · intro he
    by_contra! hne
    have hd := lt_of_le_of_ne (fcLimit_spec hx hy h).2.1 (Ne.symm hne)
    have hf : b / (b + fcLimit X Y J) < 1 := by
      rw [div_lt_one (by positivity)]
      linarith
    obtain ⟨r,hr,ht⟩ := exists_between hf
    exact hr.not_ge (eventual_le_block_bound (hu hd) (he r (le_trans (by positivity) hr.le) ht))
  · intro hz r hr hlt
    apply hl r hr
    rwa [hz, add_zero, div_self ha.ne']

end QuantumCommon
