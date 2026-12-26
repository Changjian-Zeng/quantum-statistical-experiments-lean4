import QuantumCommon.FcOneSlope

noncomputable section
namespace QuantumCommon
open Matrix QCert BlockDiagMemory Real Set Filter Topology
open scoped ComplexOrder MatrixOrder Kronecker
set_option maxHeartbeats 1800000

variable {I G U : Type} [Fintype I] [DecidableEq I] [Fintype G] [DecidableEq G]
  [Fintype U] [DecidableEq U] {X : Fin 2 → Sq I} {Y : Fin 2 → Sq G}
  {a b t : ℝ} {n m j : ℕ} {J : Finset (Fin 2)}

/-- Zero normalized excess means all strictly lower rates are attainable.
No conclusion at the threshold is required. -/
theorem fcExtra_rate_iff (hx : ∀ i, IsQuantumState (X i)) (hy : ∀ i, IsQuantumState (Y i))
    (h : ∃ l : ℕ, plainBlocks X Y (n+l) m) (hn : 0 < n) :
    fcExtraLimit X Y n m = 0 ↔
      ∀ r : ℝ, 0 ≤ r → r < (m:ℝ) / n → EventuallyFloor (plainBlocks X Y) r := by
  have hs := plain_stable X Y (fun i => (hx i).2) (fun i => (hy i).2)
  have hp : (0:ℝ) < n := Nat.cast_pos.mpr hn
  have he := (fcExtra_spec hx hy h).2.1
  constructor
  · intro hz r hr hl
    by_contra hh
    have hu : r ∈ upperBounds (blockSlopes (plainBlocks X Y)) := by
      rintro _ ⟨u,v,hu,hg,rfl⟩
      exact le_of_not_gt fun hgt => hh (eventual_of_better_block hs hu hg hr hgt)
    have hm := fcExtra_upper hx hy h hu
    rw [hz,add_zero] at hm
    exact hl.not_ge ((div_le_iff₀ hp).mpr hm)
  · intro ht
    rcases he.eq_or_lt with hz | hg
    · exact hz.symm
    by_cases hm : m = 0
    · have hz : plainBlocks X Y (1*n+0) (1*m) := by rw [hm,mul_zero]; exact hs.empty _
      have hk : fcExtra X Y n m 1 ≤ 0 := (fcExtra_min hx hy h 1).2 hz
      have hu := (fcExtra_spec hx hy h).2.2 1 (by decide)
      rw [Nat.eq_zero_of_le_zero hk,Nat.cast_zero,zero_div] at hu
      exact le_antisymm hu he
    have hd : 0 < (n:ℝ) + fcExtraLimit X Y n m := by positivity
    have hl : (m:ℝ) / (n + fcExtraLimit X Y n m) < (m:ℝ) / n :=
      div_lt_div_of_pos_left (by positivity) hp (by linarith)
    obtain ⟨r,hr,hr'⟩ := exists_between hl
    have h₀ : 0 ≤ r := (div_nonneg (Nat.cast_nonneg _) hd.le).trans hr.le
    exact False.elim (hr.not_ge ((fcExtra_lub hx hy h hg).1 ⟨h₀,ht r h₀ hr'⟩))

/-- The cost along an arbitrary feasible ray tests the ordinary rate, including
the unbounded case, without assuming attainment of the critical slope. -/
theorem fcExtra_ray_iff (hx : ∀ i, IsQuantumState (X i)) (hy : ∀ i, IsQuantumState (Y i))
    (hs : FcSampleBounds X J) (h : ∃ t, FcAt (fcBlock X n) (fcBlock Y m) J t)
    (hn : 0 < n) :
    fcLimit (fcBlock X n) (fcBlock Y m) J = 0 ↔
      ∀ r : ℝ, 0 ≤ r → r < (m:ℝ) / n → EventuallyFloor (plainBlocks X Y) r :=
  (fcExtra_zero_iff hx hy hs h).symm.trans
    (fcExtra_rate_iff hx hy (fcExtra_feasible hy hs h) hn)

/-- No conclusion about the endpoint itself is implicit in sublinear overhead. -/
theorem fcExtra_ray_lub (hx : ∀ i, IsQuantumState (X i)) (hy : ∀ i, IsQuantumState (Y i))
    (hs : FcSampleBounds X J) (h : ∃ t, FcAt (fcBlock X n) (fcBlock Y m) J t)
    (hn : 0 < n) {r : ℝ} (hr : 0 < r) (hl : IsLUB (eventualRates (plainBlocks X Y)) r) :
    fcLimit (fcBlock X n) (fcBlock Y m) J = 0 ↔ (m:ℝ) / n ≤ r := by
  rw [← fcExtra_zero_iff hx hy hs h,
    fcExtra_formula hx hy (fcExtra_feasible hy hs h) hr hl,
    max_eq_left_iff,sub_nonpos,div_le_iff₀ hr,div_le_iff₀ (Nat.cast_pos.mpr hn),mul_comm]

end QuantumCommon
