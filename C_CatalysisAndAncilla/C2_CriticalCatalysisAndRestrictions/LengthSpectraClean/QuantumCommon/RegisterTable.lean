import QuantumCommon.CommonAux
import QuantumCommon.RationalFloor
import QuantumCommon.ConeMax
import QuantumCommon.FaithfulYield

/-! One register for a full table, conditional on attaining a bounding slope. -/
namespace QuantumCommon
open QuantumCritical
variable {h a b : ℕ} (X : Experiment h a) (Y : Experiment h b)
    (hx : IsValidExperiment X) (hy : IsValidExperiment Y)

include hx hy in
theorem common_rational (p q : ℕ) (hq : 0 < q) :
    EventuallyFloor (someBlock X Y) ((p:ℝ)/q) ↔
      ∃ K : FaithfulRegister h, EventuallyFloor (fixedBlocks X Y K.rows) ((p:ℝ)/q) := by
  have he : someBlock X Y = fun n m => ∃ K, regBlock X Y K n m :=
    funext fun n => funext fun m => propext (some_iff X Y n m)
  rw [he]
  exact rational_floor (regBlock X Y) (reg_stable X Y hx hy) (reg_join X Y) p q hq

/- Attainment for some faithful auxiliary suffices. The bound need
only hold at positive input lengths. -/
include hx hy in
theorem common_table {u v : ℕ} (hv : 0 < v)
    (cap : ∀ n m, 0 < n → someBlock X Y n m → u*m ≤ v*n)
    (hit : someBlock X Y u v) :
    ∃ K : FaithfulRegister h, ∀ n m,
      someBlock X Y n m ↔ fixedBlocks X Y K.rows n m := by
  have full : ∀ K n m, regBlock X Y K n m → u*m ≤ v*n := by
    intro K n m g
    have h0 := (some_iff X Y n m).mpr ⟨K,g⟩
    by_cases hn : n = 0
    · subst n
      have hs := some_stable X Y hx hy
      have hf := hs.add (repeat_block hs h0 (v+1)) (hs.empty 1)
      simp only [zero_mul, zero_add, add_zero] at hf
      have hb := cap _ _ (by decide : 0 < 1) hf
      rw [← Nat.mul_assoc, Nat.mul_one] at hb
      by_cases hz : u*m = 0
      · exact hz.le.trans (Nat.zero_le _)
      · have hle := Nat.le_mul_of_pos_left (v+1) (Nat.pos_of_ne_zero hz)
        omega
    exact cap n m (Nat.pos_of_ne_zero hn) h0
  obtain ⟨K,H⟩ := cone_max (regBlock X Y) (reg_stable X Y hx hy) (reg_join X Y)
    u v hv full ((some_iff X Y u v).mp hit)
  exact ⟨K, fun n m => (some_iff X Y n m).trans (H n m)⟩

/- For faithful injective sources the ordinary rate upper bound is enough.
The attaining block may use a faithful auxiliary. -/
include hy in
theorem common_table_of_ordinary_bound (hb : 0 < b)
    (hf : IsFaithfulExperiment X) (hi : Function.Injective X)
    {u v : ℕ} (hu : 0 < u) (hv : 0 < v)
    (cap : (v:ℝ) / u ∈ upperBounds (blockSlopes (plainBlocks X Y)))
    (hit : someBlock X Y u v) :
    ∃ K : FaithfulRegister h, ∀ n m,
      someBlock X Y n m ↔ fixedBlocks X Y K.rows n m := by
  refine common_table X Y hf.isValid hy hv ?_ hit
  intro n m hn hm
  obtain ⟨K,g⟩ := (some_iff X Y n m).mp hm
  have ub := faithful_slope_bound X Y K.rows hb hf hi hy K.valid (by positivity) cap
  have hle : (m:ℝ)/n ≤ (v:ℝ)/u := ub ⟨n,m,hn,g,rfl⟩
  rw [div_le_div_iff₀ (by positivity) (by positivity), mul_comm (m:ℝ)] at hle
  exact_mod_cast hle

theorem five_full_table (n m : ℕ) :
    (someBlock X5 Y5 n m ↔ fixedBlocks X5 Y5 K2 n m) ∧
    (fixedBlocks X5 Y5 K2 n m ↔ m ≤ n) := by
  have s := some_stable X5 Y5 isFaithful_X5.isValid isFaithful_Y5.isValid
  have hK : fixedBlocks X5 Y5 K2 n m → someBlock X5 Y5 n m :=
    fun g => (some_iff X5 Y5 n m).mpr ⟨⟨2,K2,faithful_bit⟩,g⟩
  by_cases hn : n = 0
  · subst n
    have upper (g : someBlock X5 Y5 0 m) : m ≤ 0 := by
      have h := s.add (s.add g g) (s.empty 1)
      have le := (faithful_fibers 1 (m+m) (by decide)).1.mp h
      omega
    have lower (l : m ≤ 0) : fixedBlocks X5 Y5 K2 0 m := by
      have he : m = 0 := by omega
      subst m
      exact (fixed_stable X5 Y5 K2 (fun i => (isFaithful_X5 i).2)
        (fun i => (isFaithful_Y5 i).2)).empty 0
    exact ⟨⟨fun g => lower (upper g),hK⟩,⟨fun g => upper (hK g),lower⟩⟩
  have hn' := Nat.pos_of_ne_zero hn
  exact ⟨(faithful_fibers n m hn').1.trans (fixed_five_iff n m hn').symm,
    fixed_five_iff n m hn'⟩

end QuantumCommon
