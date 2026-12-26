import MaximumSupport

noncomputable section
namespace RowMaximum
open QuantumCommon RowLists ListSpectrum RowCompare RowTransform Filter
open scoped Classical
set_option maxHeartbeats 1800000
variable {T : Type} {X : Table T}
open RowMask RowSpectrum Real
open PositiveCharacters (Strict)
namespace Scale
variable (p : Scale X)

open scoped Topology
variable [Fintype T] {i : T} {w : Weights T} {q : ℝ}

theorem regularize (law : p.Formula i w q) (v : Letter X) {a : ℝ} (ha : 0 < a) :
    q * (log (v.x i + a) - ∑ j, w.w j * log (v.x j + a)) ≤ p.level v := by
  let z := restrictLetter X (fun _ => a) (fun _ => ha)
  have hz : Strict z.x := fun _ => ha
  have h : p.level z = 0 := by
    rw [p.level_point _ hz]
    change max 0 (p.reading (state (weight X a ha))) = 0
    rw [p.weight_zero,max_self]
  have hv : Strict (v+z).x := fun j => add_pos_of_nonneg_of_pos (v.nn j) ha
  have b := p.level_add v z
  rw [h,max_eq_left (p.nonnegative v),p.level_point _ hv,law] at b
  exact (max_le_iff.mp b).2

theorem lower_present (hq : 0 < q) (law : p.Formula i w q) {v : Letter X} (h : v.x i ≠ 0) :
    q * (log (v.x i) - meanLog w v.x) ≤ p.level v := by
  have l (j : T) (hj : v.x j ≠ 0) :
      Tendsto (fun a => log (v.x j + a)) (𝓝[>] (0:ℝ)) (𝓝 (log (v.x j))) := by
    have e : Tendsto (fun a => v.x j + a) (𝓝[>] (0:ℝ)) (𝓝 (v.x j + 0)) :=
      tendsto_const_nhds.add nhdsWithin_le_nhds
    rw [add_zero] at e
    exact e.log hj
  have t : Tendsto (fun a => ∑ j, w.w j * log (v.x j + a))
      (𝓝[>] (0:ℝ)) (𝓝 (meanLog w v.x)) := by
    refine tendsto_finsetSum _ fun j _ => ?_
    by_cases hj : w.w j = 0
    · simp [hj]
    exact (l j (p.on_support hq law h j hj)).const_mul _
  exact le_of_tendsto (((l i h).sub t).const_mul q)
    (eventually_mem_nhdsWithin.mono fun _ a => p.regularize law v a)

theorem level_peak (hq : 0 < q) (law : p.Formula i w q) (Y : Table T) (hy : Y ∈ domain X)
    (h : 0 < p.reading (lift X Y hy)) :
    p.reading (lift X Y hy) = q * peak i w Y := by
  have ub : p.reading (lift X Y hy) ≤ max 0 (q * peak i w Y) := by
    refine (p.cap (le_max_left _ _) (embed Y hy)).mpr ?_
    intro a
    let v := atIndex (embed Y hy) a
    by_cases e : Y.row i a = 0
    · exact (p.upper_absent hq law (v := v) e).trans (le_max_left _ _)
    refine (p.level_le v).trans ?_
    rw [p.level_point _ (fill_strict v),law,fill_log,fill_mean]
    exact max_le_max le_rfl (mul_le_mul_of_nonneg_left
      (shift_le w (lt_of_le_of_ne (Y.nonneg i a) (Ne.symm e))) hq.le)
  refine le_antisymm ((le_max_iff.mp ub).resolve_left h.not_ge) ?_
  obtain ⟨a,ha,e⟩ := peak_spec i w Y
  rw [e]
  exact (p.lower_present hq law (v := atIndex (embed Y hy) a) ha.ne').trans
    ((p.cap h.le (embed Y hy)).mp le_rfl a)

end Scale
end RowMaximum