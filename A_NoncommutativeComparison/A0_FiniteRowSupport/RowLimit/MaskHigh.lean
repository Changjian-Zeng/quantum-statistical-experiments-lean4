import MaskLow

noncomputable section
namespace RowMask
open QuantumCommon RowLists ListSpectrum RowSpectrum RowCompare Real
open scoped Classical
set_option maxHeartbeats 2400000
variable {T J : Type} [Fintype J] {X : Table T} {F : RowCompare.System X → ℝ}

variable [Fintype T] {i : T} {w : Weights T} {q : ℝ}

theorem Character.high_mark (hf : Character F) (hm : Larger F) (hq : 0 ≤ q)
    (law : HighOnPositive F i w q) (v : Letter X) :
    Accepted F v ↔ v.x i ≠ 0 := by
  have m := probe_interval w v
  have p := law _ (probe_strict v)
  have lp : 0 < log 2 := Real.log_pos (by norm_num)
  constructor
  · intro hv hz
    rw [hf.accepted_probe hv,probe_off hz,Real.log_one] at p
    linarith [mul_nonneg hq m.1]
  intro hi
  by_contra hn
  have r : value F (probe v) ≤ 1 := by
    have e := hf.sub hm 1 (cut v)
    rw [hf.value_one,hf.rejected hn,add_zero] at e
    exact e
  have e := Real.log_le_log (hf.value_pos _ (probe_strict v)) r
  rw [Real.log_one] at e
  rw [probe_on hi] at p
  linarith [mul_nonneg hq (sub_nonneg.mpr m.2)]

theorem Character.high_weight (hf : Character F) (hm : Larger F) (hq : 0 < q)
    (law : HighOnPositive F i w q) {v : Letter X} (hi : v.x i ≠ 0) :
    ∀ j, w.w j ≠ 0 → v.x j ≠ 0 := by
  have h := (hf.high_mark hm hq.le law v).mpr hi
  have p := law _ (probe_strict v)
  rw [hf.accepted_probe h,probe_on hi] at p
  apply probe_rigid
  have z : q * (log 2 - meanLog w (probe v).x) = 0 := by linarith
  exact (sub_eq_zero.mp ((mul_eq_zero.mp z).resolve_left hq.ne')).symm

theorem Character.admitted (hf : Character F) (hm : Larger F) (hx : shared X)
    (hq : 0 < q) (law : HighOnPositive F i w q) : admits i w X := by
  intro j hj a ha
  exact hf.high_weight hm hq law (v := atIndex (embed X (domain_origin hx)) a) ha j hj

theorem Character.high_letter (hf : Character F) (hm : Larger F) (hq : 0 ≤ q)
    (law : HighOnPositive F i w q) (v : Letter X) :
    value F v = v.x i * exp (q * (log (v.x i) - meanLog w v.x)) := by
  rw [hf.factor v]
  by_cases hi : v.x i = 0
  · have h : ¬ Accepted F v := fun hv => (hf.high_mark hm hq law v).mp hv hi
    rw [hf.rejected h,hi,zero_mul,zero_mul]
  have h := (hf.high_mark hm hq law v).mpr hi
  unfold Accepted at h
  have e := congrArg Real.exp (law _ (fill_strict v))
  rw [Real.exp_log (hf.value_pos _ (fill_strict v)),fill_log,fill_mean,Real.exp_add,
    Real.exp_log (lt_of_le_of_ne (v.nn i) (Ne.symm hi))] at e
  rw [h,one_mul,e]

theorem Character.high_lift (hf : Character F) (hm : Larger F) (hq : 0 ≤ q)
    (law : HighOnPositive F i w q) (Y : Table T) (hy : Y ∈ domain X) :
    F (lift X Y hy) = high i w q Y := by
  rw [hf.expand,high]
  exact Finset.sum_congr rfl fun a _ => hf.high_letter hm hq law _

theorem Character.high_complete (hf : Character F) (hm : Larger F) (hx : shared X)
    (ht : 1 < F (lift X X (domain_origin hx))) :
    ∃ (i : T) (w : Weights T) (q : ℝ), admits i w X ∧ w.w i = 0 ∧ 0 < q ∧
      ∀ Y (hy : Y ∈ domain X), F (lift X Y hy) = high i w q Y := by
  obtain ⟨i,w,q,hq,r,law⟩ := hf.interior_high hm
  have hp : 0 < q := by
    rcases hq.eq_or_lt with h|h
    · rw [hf.high_lift hm hq law,high,← h] at ht
      simp [X.norm] at ht
    exact h
  exact ⟨i,w,q,hf.admitted hm hx hp law,r hp,hp,hf.high_lift hm hq law⟩

end RowMask

#print axioms RowMask.Character.high_complete
