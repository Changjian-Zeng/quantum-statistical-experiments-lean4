import QuantumCommon.FcOneCompare

noncomputable section
namespace QuantumCommon
open Matrix QCert BlockDiagMemory Real Set Filter Topology
open scoped ComplexOrder MatrixOrder Kronecker
set_option maxHeartbeats 1800000

variable {I G U : Type} [Fintype I] [DecidableEq I] [Fintype G] [DecidableEq G]
  [Fintype U] [DecidableEq U] {X : Fin 2 → Sq I} {Y : Fin 2 → Sq G}
  {a b t : ℝ} {n m j : ℕ} {J : Finset (Fin 2)}

variable {r : ℝ}

/-- A finite upper bound on all achievable slopes bounds every ray.
Padding by a single input allows zero initial lengths. -/
theorem fcExtra_upper (hx : ∀ i, IsQuantumState (X i)) (hy : ∀ i, IsQuantumState (Y i))
    (h : ∃ l : ℕ, plainBlocks X Y (n+l) m)
    (hr : r ∈ upperBounds (blockSlopes (plainBlocks X Y))) :
    (m : ℝ) ≤ r * (n + fcExtraLimit X Y n m) := by
  have hs := plain_stable X Y (fun i => (hx i).2) (fun i => (hy i).2)
  have ht := (fcExtra_spec hx hy h).1
  have ht' := ((tendsto_const_nhds (x := (n:ℝ))).add ht).add tendsto_one_div_atTop_nhds_zero_nat
  rw [add_zero] at ht'
  apply ge_of_tendsto (ht'.const_mul r)
  filter_upwards [eventually_gt_atTop 0] with k hk
  have hh : plainBlocks X Y (k*n+fcExtra X Y n m k) (k*m) := (fcExtra_min hx hy h k).1
  have hg : plainBlocks X Y (k*n+fcExtra X Y n m k+1) (k*m) := hs.add hh (hs.empty 1)
  have hu : ((↑(k*m : ℕ):ℝ) / ↑(k*n+fcExtra X Y n m k+1 : ℕ)) ≤ r :=
    hr ⟨_,_,Nat.succ_pos _,hg,rfl⟩
  rw [div_le_iff₀ (by positivity)] at hu
  push_cast at hu
  have hp : (0:ℝ) < k := Nat.cast_pos.mpr hk
  apply (mul_le_mul_iff_right₀ hp).mp
  field_simp
  linarith

/-- A positive extra length excludes every better block by exact repetition. -/
theorem fcExtra_repeat (hx : ∀ i, IsQuantumState (X i)) (hy : ∀ i, IsQuantumState (Y i))
    (h : ∃ l : ℕ, plainBlocks X Y (n+l) m) (he : 0 < fcExtraLimit X Y n m)
    {u v : ℕ} (g : plainBlocks X Y u v) (hv : 0 < v) :
    (v : ℝ) * (n + fcExtraLimit X Y n m) ≤ u * (m:ℝ) := by
  have hs := plain_stable X Y (fun i => (hx i).2) (fun i => (hy i).2)
  have hu := repeat_block hs g m
  have hp : (0:ℝ) < v := Nat.cast_pos.mpr hv
  have hl := (fcExtra_spec hx hy h).2.2 v hv
  rw [le_div_iff₀ hp] at hl
  have hm : v*n ≤ u*m := by
    by_contra! hc
    have hw : plainBlocks X Y (v*n + 0) (v*m) := by
      have hw' := hs.add hu (hs.empty (v*n - u*m))
      rwa [Nat.add_zero,Nat.add_sub_of_le hc.le] at hw'
    have hz : fcExtra X Y n m v ≤ 0 := (fcExtra_min hx hy h v).2 hw
    have hz' : (fcExtra X Y n m v : ℝ) ≤ 0 := by exact_mod_cast hz
    exact (mul_pos he hp).not_ge (hl.trans hz')
  have hw : plainBlocks X Y (v*n + (u*m - v*n)) (v*m) := by
    rw [Nat.add_sub_of_le hm]
    exact hu
  have hb : fcExtra X Y n m v ≤ u*m - v*n := (fcExtra_min hx hy h v).2 hw
  have hc : (fcExtra X Y n m v : ℝ) ≤ ↑(u*m - v*n : ℕ) := Nat.cast_le.mpr hb
  rw [Nat.cast_sub hm, Nat.cast_mul,Nat.cast_mul] at hc
  linarith

/-- At positive normalized excess the ordinary rate is exactly determined. -/
theorem fcExtra_lub (hx : ∀ i, IsQuantumState (X i)) (hy : ∀ i, IsQuantumState (Y i))
    (h : ∃ l : ℕ, plainBlocks X Y (n+l) m) (he : 0 < fcExtraLimit X Y n m) :
    IsLUB (eventualRates (plainBlocks X Y)) ((m:ℝ) / (n + fcExtraLimit X Y n m)) := by
  have hs := plain_stable X Y (fun i => (hx i).2) (fun i => (hy i).2)
  have hp : 0 < (n : ℝ) + fcExtraLimit X Y n m := by positivity
  apply (block_lub_iff hs).mp
  refine ⟨?_,fun r hr => (div_le_iff₀ hp).mpr (fcExtra_upper hx hy h hr)⟩
  rintro _ ⟨u,v,hu,g,rfl⟩
  by_cases hv : v = 0
  · rw [hv, Nat.cast_zero,zero_div]
    positivity
  · rw [div_le_div_iff₀ (by positivity) hp,mul_comm (m:ℝ)]
    exact fcExtra_repeat hx hy h he g (Nat.pos_of_ne_zero hv)

/-- An exact comparison with all upper bounds, valid also for unbounded rates. -/
theorem fcExtra_slope_iff (hx : ∀ i, IsQuantumState (X i)) (hy : ∀ i, IsQuantumState (Y i))
    (h : ∃ l : ℕ, plainBlocks X Y (n+l) m) (hr : 0 ≤ r) :
    (m:ℝ) ≤ r * (n + fcExtraLimit X Y n m) ↔
      (m:ℝ) ≤ r * n ∨ r ∈ upperBounds (eventualRates (plainBlocks X Y)) := by
  have he := (fcExtra_spec hx hy h).2.1
  constructor
  · intro hm
    rcases he.eq_or_lt with hz | hp
    · left
      simpa [← hz] using hm
    · right
      have hl := (div_le_iff₀ (by positivity : 0 < (n:ℝ) + fcExtraLimit X Y n m)).mpr hm
      exact fun _ hh => ((fcExtra_lub hx hy h hp).1 hh).trans hl
  · rintro (hm | hu)
    · exact hm.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right he) hr)
    · rw [← plain_upper_eq X Y hx hy] at hu
      exact fcExtra_upper hx hy h hu

/-- For a finite positive rate the normalized excess is its reciprocal deficit. -/
theorem fcExtra_formula (hx : ∀ i, IsQuantumState (X i)) (hy : ∀ i, IsQuantumState (Y i))
    (h : ∃ l : ℕ, plainBlocks X Y (n+l) m) (hr : 0 < r)
    (hl : IsLUB (eventualRates (plainBlocks X Y)) r) :
    fcExtraLimit X Y n m = max 0 ((m:ℝ) / r - n) := by
  have he := (fcExtra_spec hx hy h).2.1
  rcases he.eq_or_lt with hz | hp
  · have hm := (fcExtra_slope_iff hx hy h hr.le).mpr (Or.inr hl.1)
    rw [← hz,add_zero,mul_comm] at hm
    rw [← hz,max_eq_left (sub_nonpos.mpr ((div_le_iff₀ hr).mpr hm))]
  · have hu := hl.unique (fcExtra_lub hx hy h hp)
    have hm := (eq_div_iff (by positivity : (n:ℝ) + fcExtraLimit X Y n m ≠ 0)).mp hu
    have hg : (m:ℝ) / r = n + fcExtraLimit X Y n m :=
      (div_eq_iff hr.ne').mpr (by rw [mul_comm,hm])
    rw [hg,add_sub_cancel_left,max_eq_right hp.le]

theorem fcExtra_unbounded (hx : ∀ i, IsQuantumState (X i)) (hy : ∀ i, IsQuantumState (Y i))
    (h : ∃ l : ℕ, plainBlocks X Y (n+l) m)
    (hu : ¬ BddAbove (eventualRates (plainBlocks X Y))) :
    fcExtraLimit X Y n m = 0 := by
  rcases (fcExtra_spec hx hy h).2.1.eq_or_lt with hz | hp
  · exact hz.symm
  · exact False.elim (hu ⟨_,(fcExtra_lub hx hy h hp).1⟩)

end QuantumCommon
