import QuantumCommon.FcLimit
import QuantumCommon.FcOneAnchor

noncomputable section
namespace QuantumCommon
open Matrix QCert BlockDiagMemory Set Filter Topology Real
open scoped ComplexOrder MatrixOrder Kronecker
set_option maxHeartbeats 1800000

variable {I G U V : Type} [Fintype I] [DecidableEq I] [Fintype G] [DecidableEq G]
  [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V]
  {X : Fin 2 → Sq I} {Y : Fin 2 → Sq G} {Z : Fin 2 → Sq U}
  {p r : Fin 2 → ℝ} {s t : ℝ} {J : Finset (Fin 2)} {n k : ℕ}

def FcAtLeastOne (X : Fin 2 → Sq I) (Y : Fin 2 → Sq G) : Prop :=
  ∀ r : ℝ, 0 ≤ r → r < 1 → EventuallyFloor (plainBlocks X Y) r

/-- Lower estimate by spending a vanishing rounding term on the sample count. -/
theorem fcRate_lower (hx : ∀ i, IsQuantumState (X i)) (hy : ∀ i, IsQuantumState (Y i))
    (h : ∃ t, FcAt X Y J t) {a r : ℝ} (ha : 0 < a) (hr : 0 ≤ r)
    (hs : ∀ n : ℕ, ∃ k : ℕ, plainBlocks X Y (n+k) n ∧
      k ≤ ⌈fcBlockCost X Y J n / a⌉₊)
    (hlt : r < a / (a+fcLimit X Y J)) :
    EventuallyFloor (plainBlocks X Y) r := by
  obtain ⟨ht,hp,_⟩ := fcLimit_spec hx hy h
  have h' : r * (1 + fcLimit X Y J / a + 0) < 1 := by
    rw [lt_div_iff₀ (by positivity)] at hlt
    rw [add_zero,show 1 + fcLimit X Y J / a = (a+fcLimit X Y J)/a by field_simp,
      ← mul_div_assoc,div_lt_iff₀ ha,one_mul]
    exact hlt
  have hh := (tendsto_const_nhds (x := r)).mul
    (((tendsto_const_nhds (x := (1:ℝ))).add (ht.div_const a)).add tendsto_one_div_atTop_nhds_zero_nat)
  obtain ⟨n,hpos,hsmall⟩ := ((eventually_gt_atTop (0:ℕ)).and
    (hh.eventually (gt_mem_nhds h'))).exists
  obtain ⟨k,hk,hceil⟩ := hs n
  have hn : (0:ℝ) < n := Nat.cast_pos.mpr hpos
  have hb : (k:ℝ) < fcBlockCost X Y J n / a + 1 :=
    lt_of_le_of_lt (by exact_mod_cast hceil)
      (Nat.ceil_lt_add_one (div_nonneg (fcCost_nonneg (fcBlock_finite hx hy h n)) ha.le))
  apply eventual_of_better_block (plain_stable X Y (fun i => (hx i).2) (fun i => (hy i).2))
    (by omega : 0 < n+k) hk hr
  rw [lt_div_iff₀ (by positivity : (0:ℝ) < ↑(n+k)),Nat.cast_add]
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left (add_le_add_right hb.le _) hr)
  have he := mul_lt_mul_of_pos_right (show r * (1+fcBlockCost X Y J n / n / a+1/n) < 1 from hsmall) hn
  rw [one_mul] at he
  convert he using 1
  field_simp
  ring

end QuantumCommon
