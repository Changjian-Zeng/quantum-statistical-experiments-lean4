import QuantumCommon.FcPowFiniteEqual
import QuantumCommon.FcFlagLimit

/-! A positive threshold sets the asymptotic rate of its own flagged
experiment to one, without forcing exact equality at any finite length. -/
noncomputable section
namespace QuantumCommon
open Matrix QCert BlockDiagMemory Real
open scoped ComplexOrder
set_option maxHeartbeats 1800000

variable {I G : Type} [Fintype I] [DecidableEq I] [Fintype G] [DecidableEq G]
  {X : Fin 2 → Sq I} {Y : Fin 2 → Sq G} {J : Finset (Fin 2)}

open Filter Topology
variable {n m : ℕ} {s : ℝ}

/-- If at least as many inputs as outputs are available, the full flag
allowance can be used even after dropping the surplus unmarked inputs. -/
theorem fcRows_block_supply (hx : ∀ i, IsQuantumState (X i))
    (hy : ∀ i, IsQuantumState (Y i)) (hf : ∃ t, FcAt X Y J t)
    (hs : 0 ≤ s) (hm : m ≤ n) (hc : fcBlockCost X Y J m ≤ n*s) :
    plainBlocks (fcRows X (fcMass J s)) Y n m := by
  apply (fcRows_power_iff hx (fcBlock_state hy m) hs n).mpr
  exact fcAt_transport (discard_power X (fun i => (hx i).2) hm) (exact_id _)
    ((fcCost_iff (fcBlock_state hx m) (fcBlock_finite hx hy hf m) _).mpr hc)

/-- Surplus unmarked inputs may instead be supplied before any candidate
conversion with more outputs than inputs. -/
theorem fcRows_block_bound (hx : ∀ i, IsQuantumState (X i))
    (hy : ∀ i, IsQuantumState (Y i)) (hf : ∃ t, FcAt X Y J t)
    (hs : 0 ≤ s) (hn : n ≤ m) (hm : 0 < m)
    (h : plainBlocks (fcRows X (fcMass J s)) Y n m) :
    fcLimit X Y J * m ≤ n*s := by
  have he := (fcRows_power_iff hx (fcBlock_state hy m) hs n).mp h
  have hu := fcAt_transport (discard_power X (fun i => (hx i).2) hn) (exact_id _) he
  exact (le_div_iff₀ (Nat.cast_pos.mpr hm : (0:ℝ) < m)).mp (fcLimit_le hx hy hf hm hu)

theorem fcCritical_upper (hx : ∀ i, IsQuantumState (X i))
    (hy : ∀ i, IsQuantumState (Y i)) (hf : ∃ t, FcAt X Y J t)
    (hp : 0 < fcLimit X Y J)
    (h : plainBlocks (fcRows X (fcMass J (fcLimit X Y J))) Y n m) : m ≤ n := by
  by_contra! hn
  have hu := fcRows_block_bound hx hy hf hp.le hn.le (Nat.zero_le n |>.trans_lt hn) h
  rw [mul_comm] at hu
  exact (mul_lt_mul_of_pos_right (Nat.cast_lt.mpr hn) hp).not_ge hu

theorem fcCritical_lower (hx : ∀ i, IsQuantumState (X i))
    (hy : ∀ i, IsQuantumState (Y i)) (hf : ∃ t, FcAt X Y J t)
    (hp : 0 < fcLimit X Y J) {r : ℝ} (hr : 0 ≤ r) (hl : r < 1) :
    EventuallyFloor (plainBlocks (fcRows X (fcMass J (fcLimit X Y J))) Y) r := by
  let L := fcLimit X Y J
  obtain ⟨ht,_,hu⟩ := fcLimit_spec hx hy hf
  have hg := (tendsto_const_nhds (x := r)).mul
    ((ht.div_const L).add tendsto_one_div_atTop_nhds_zero_nat)
  have hL : 0 < L := hp
  have he : r*(fcLimit X Y J/L + 0) < 1 := by
    rw [add_zero,show fcLimit X Y J / L = 1 from div_self hp.ne',mul_one]
    exact hl
  obtain ⟨k,hk,hsmall⟩ := ((eventually_gt_atTop (0:ℕ)).and
    (hg.eventually (gt_mem_nhds he))).exists
  have hk' : (0:ℝ) < k := Nat.cast_pos.mpr hk
  let C := fcBlockCost X Y J k
  let j := ⌈C/L⌉₊
  have hc : C ≤ (j:ℝ)*L := (div_le_iff₀ hL).mp (Nat.le_ceil _)
  have hj : k ≤ j := by
    have ha : (k:ℝ)*L ≤ C := by
      rw [mul_comm]
      exact (le_div_iff₀ hk').mp (hu k hk)
    exact Nat.cast_le.mp (le_of_mul_le_mul_right (ha.trans hc) hL)
  have hx' := fcRows_state hx (fun i => (fcMass_pos J L i).le) (fcMass_le J hL.le)
  apply eventual_of_better_block
    (plain_stable _ _ (fun i => (hx' i).2) (fun i => (hy i).2))
    (hk.trans_le hj) (fcRows_block_supply hx hy hf hL.le hj hc) hr
  have hj' : (j:ℝ) < C/L + 1 := Nat.ceil_lt_add_one
    (div_nonneg (fcCost_nonneg (fcBlock_finite hx hy hf k)) hL.le)
  rw [lt_div_iff₀ (Nat.cast_pos.mpr (hk.trans_le hj))]
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left hj'.le hr)
  have hu' := mul_lt_mul_of_pos_right
    (show r*(C/k/L + 1/k) < 1 from hsmall) hk'
  rw [one_mul] at hu'
  convert hu' using 1
  field_simp

theorem fcCritical_rate (hx : ∀ i, IsQuantumState (X i))
    (hy : ∀ i, IsQuantumState (Y i)) (hf : ∃ t, FcAt X Y J t)
    (hp : 0 < fcLimit X Y J) :
    IsLUB (blockSlopes (plainBlocks (fcRows X (fcMass J (fcLimit X Y J))) Y)) 1 ∧
    IsLUB (eventualRates (plainBlocks (fcRows X (fcMass J (fcLimit X Y J))) Y)) 1 := by
  have hx' := fcRows_state hx (fun i => (fcMass_pos J _ i).le) (fcMass_le J hp.le)
  have hb := plain_stable _ _ (fun i => (hx' i).2) (fun i => (hy i).2)
  have hu : 1 ∈ upperBounds
      (blockSlopes (plainBlocks (fcRows X (fcMass J (fcLimit X Y J))) Y)) := by
    rintro _ ⟨a,b,ha,h,rfl⟩
    exact (div_le_one (Nat.cast_pos.mpr ha : (0:ℝ) < a)).mpr
      (Nat.cast_le.mpr (fcCritical_upper hx hy hf hp h))
  have hl := (block_limit_iff hb).mpr
    ⟨zero_le_one,fun _ hr hh => fcCritical_lower hx hy hf hp hr hh,
      fun _ hr h => hr.not_ge (eventual_le_block_bound hu h)⟩
  exact ⟨hl,(block_lub_iff hb).mp hl⟩

theorem fcCritical_exact_iff (hx : ∀ i, IsQuantumState (X i))
    (hy : ∀ i, IsQuantumState (Y i)) (hf : ∃ t, FcAt X Y J t)
    (hn : 0 < n) :
    plainBlocks (fcRows X (fcMass J (fcLimit X Y J))) Y n n ↔
      fcBlockCost X Y J n / n = fcLimit X Y J := by
  obtain ⟨_,hp,hu⟩ := fcLimit_spec hx hy hf
  rw [show plainBlocks (fcRows X (fcMass J (fcLimit X Y J))) Y n n ↔ _ from
    fcRows_power_iff hx (fcBlock_state hy n) hp n,
    fcCost_iff (fcBlock_state hx n) (fcBlock_finite hx hy hf n),
    mul_comm,← div_le_iff₀ (Nat.cast_pos.mpr hn : (0:ℝ) < n)]
  exact ⟨fun h => le_antisymm h (hu n hn),fun h => h.le⟩

end QuantumCommon
