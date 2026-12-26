import QuantumCommon.OrderGridAux
import QuantumCommon.OrderScaleCycle
import QuantumCommon.OrderSourceGroup

/-! A cyclic lift after grouping input and output letters. The single
assisted block has exactly the requested input and output lengths. -/
namespace QuantumCommon
open QCert Matrix Real BlockDiagMemory Filter
open scoped ComplexOrder Kronecker
set_option maxHeartbeats 1300000
variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    {A B P : Sq I} {K L S : Sq J} {x y a s : ℝ} {n m : ℕ}

variable {t r : ℝ}

theorem cycle_block {X : Fin 2 → Sq I} {Y : Fin 2 → Sq J}
    (hx : ∀ i, IsQuantumState (X i)) (hy : ∀ i, IsQuantumState (Y i))
    (hnx : X 0*X 1 ≠ 0) (hny : Y 0*Y 1 ≠ 0)
    {k : ℕ} (hk : 0 < k) (h : plainBlocks X Y (k*n) (k*m)) : overlapBlocks X Y n m :=
  cycle_factor (grouped_state hx n) (grouped_state hy m)
    (grouped_nonzero hnx n) (grouped_nonzero hny m) hk ((grouped_blocks X Y k n m).mp h)

theorem cycle_cross_block (hx : x ∈ Set.Ioc (0:ℝ) 1) (hy : y ∈ Set.Ioc (0:ℝ) 1)
    (ha : IsQuantumState A) (hb : IsQuantumState B) (hm : 0 < m)
    {k : ℕ} (hk : 0 < k) (h : plainBlocks (crossPair x y) (binaryRows A B) (k*n) (k*m)) :
    overlapBlocks (crossPair x y) (binaryRows A B) n m := by
  refine cycle_block ?_ ?_ (grid_source_nonorth hx hy)
    (grid_target_nonorth hx hy ha hb (Nat.mul_pos hk hm) h) hk h
  · intro i
    fin_cases i
    · exact crossLeft_state ⟨hx.1.le,hx.2⟩
    · exact crossRight_state ⟨hy.1.le,hy.2⟩
  · intro i
    fin_cases i
    · exact ha
    · exact hb

theorem overlap_single_test (hx : x ∈ Set.Ioc (0:ℝ) 1) (hy : y ∈ Set.Ioc (0:ℝ) 1)
    (ha : IsQuantumState A) (hb : IsQuantumState B) (hm : 0 < m)
    (he : (n:ℝ)*log (x/y) = m*t) :
    let R := commonRoot A (tiltRow B t)
    overlapBlocks (crossPair x y) (binaryRows A B) n m ↔
      x^n < R^m ∨ (x^n = R^m ∧ R ∈ commonTraces A (tiltRow B t)) := by
  intro R
  refine ⟨overlap_block_bound hx hy ha hb hm he,?_⟩
  intro hw
  have g := (overlap_ray hx hy ha hb hm he).2.mp hw
  obtain ⟨k,hk,h⟩ := ((eventually_gt_atTop (0:ℕ)).and g).exists
  exact cycle_cross_block hx hy ha hb hm hk h

theorem overlap_real_lattice (hx : x ∈ Set.Ioo (0:ℝ) 1) (hy : y ∈ Set.Ioo (0:ℝ) 1)
    (ha : IsQuantumState A) (hb : IsQuantumState B) (hr : 0 < r)
    (he : log (x/y) = r*t) :
    let R := commonRoot A (tiltRow B t)
    let test := x ≤ R^r ∧ (x = R^r → ∀ i j : ℕ, 0 < i → (j:ℝ) = r*i →
        R ∈ commonTraces A (tiltRow B t))
    let F := overlapBlocks (crossPair x y) (binaryRows A B)
    (test ↔ EventuallyFloor F r) ∧
    (test ↔ ∀ i j : ℕ, 0 < i → (j:ℝ) ≤ r*i → F i j) := by
  intro R test F
  have hx' : x ∈ Set.Ioc (0:ℝ) 1 := ⟨hx.1,hx.2.le⟩
  have hy' : y ∈ Set.Ioc (0:ℝ) 1 := ⟨hy.1,hy.2.le⟩
  have full : test → ∀ i j : ℕ, 0 < i → (j:ℝ) ≤ r*i → F i j := by
    rintro ⟨le,hm⟩ i j hi hij
    rcases j.eq_zero_or_pos with e|hj
    · subst j
      exact grid_empty hx' hy' ha hb i
    rcases hij.lt_or_eq with hlt|eq
    · obtain ⟨k,hk,h⟩ := grid_off_line hx hy ha hb hr he le hi hj hlt
      exact cycle_cross_block hx' hy' ha hb hj hk h
    obtain ⟨he',hl',heq⟩ := grid_match hx.1 hi eq he (psd_root_nn ha.1 (tiltRow_psd hb.1 t))
    apply (overlap_single_test hx' hy' ha hb hj he').mpr
    exact le.lt_or_eq.imp hl' (fun e => ⟨heq e,hm e i j hi eq⟩)
  have f (h : ∀ i j : ℕ, 0 < i → (j:ℝ) ≤ r*i → F i j) : EventuallyFloor F r :=
    ⟨1,fun i hi => h _ _ hi (Nat.floor_le (by positivity))⟩
  have b : EventuallyFloor F r → test := grid_necessary hx' hy' ha hb hr he
  exact ⟨⟨fun t => f (full t),b⟩,⟨full,fun h => b (f h)⟩⟩

end QuantumCommon
