import MaximumPad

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

theorem weight_nonpos {c : ℝ} (hc : 0 < c) : p.reading (state (weight X c hc)) ≤ 0 := by
  have b (n : ℕ) : p.reading (state (weight X (n+1) (by positivity))) = 0 := by
    induction n with
    | zero => simp only [Nat.cast_zero,zero_add]; exact p.reading_one
    | succ n ih =>
      push_cast
      rw [RowCompare.scalar_sum X (by positivity) zero_lt_one,p.reading_add,ih]
      change max 0 (p.reading 1) = 0
      rw [p.reading_one,max_self]
  obtain ⟨n,hn⟩ := exists_nat_gt c
  have e := congrArg p.reading (RowCompare.scalar_sum X hc (show 0 < (n:ℝ)+1-c by linarith))
  simp only [add_sub_cancel,p.reading_add,b] at e
  exact (max_le_iff.mp e.ge).1

theorem weight_zero {c : ℝ} (hc : 0 < c) : p.reading (state (weight X c hc)) = 0 := by
  have e := congrArg p.reading (RowCompare.scalar_mul X hc (inv_pos.mpr hc))
  simp only [mul_inv_cancel₀ hc.ne',p.reading_mul] at e
  change p.reading 1 = _ at e
  rw [p.reading_one] at e
  linarith [p.weight_nonpos hc,p.weight_nonpos (inv_pos.mpr hc)]

def point (v : Letter X) (hv : Strict v.x) := p.reading (state (onePoint v hv))

theorem level_point (v : Letter X) (hv : Strict v.x) : p.level v = max 0 (p.point v hv) := by
  have e : state (single v) = 1 + state (onePoint v hv) := at_pad (onePoint v hv)
  rw [level,e,p.reading_add,p.reading_one,← max_assoc,max_self]
  rfl

theorem point_mul (x y : Letter X) (hx : Strict x.x) (hy : Strict y.x) :
    p.point (x*y) (fun i => mul_pos (hx i) (hy i)) = p.point x hx + p.point y hy := by
  unfold point
  rw [← p.reading_mul]
  exact congrArg p.reading (relabel_eq (A := onePoint (x*y) (fun i => mul_pos (hx i) (hy i)))
    (B := RowCompare.join (onePoint x hx) (onePoint y hy))
    (Equiv.prodUnique Unit Unit).symm (fun _ _ => rfl))

theorem point_add (x y : Letter X) (hx : Strict x.x) (hy : Strict y.x) :
    p.point (x+y) (fun i => add_pos (hx i) (hy i)) ≤ max (p.point x hx) (p.point y hy) := by
  unfold point
  rw [← p.reading_add]
  apply p.reading_mono
  refine ⟨fun _ _ => 1,fun _ _ => zero_le_one,fun _ => ?_,fun t i => ?_⟩
  · change ∑ _ : Unit, (1:ℝ) = 1
    simp
  change ∑ j : Unit ⊕ Unit, 1 * Sum.elim (fun _ => x.x t) (fun _ => y.x t) j = x.x t + y.x t
  simp [Fintype.sum_sum_type]

def cone (x : T → ℝ) : ℝ :=
  if h : Strict x then exp (p.point (restrictLetter X x h) (fun _ => h _)) else 0

theorem cone_law : PositiveCharacters.Character p.cone := by
  refine ⟨?_,?_,?_⟩
  · intro x hx
    rw [cone,dite_eq_left hx]
    exact Real.exp_pos _
  · rw [cone,dite_eq_left PositiveCharacters.strict_one]
    change exp (p.reading 1) = 1
    rw [p.reading_one,Real.exp_zero]
  intro x hx y hy
  have h : Strict (x*y) := fun i => mul_pos (hx i) (hy i)
  unfold cone
  rw [dite_eq_left hx,dite_eq_left hy,dite_eq_left h,← Real.exp_add]
  exact congrArg exp (p.point_mul (restrictLetter X x hx) (restrictLetter X y hy)
    (fun _ => hx _) (fun _ => hy _))

theorem cone_degree : PositiveCharacters.DegreeZero p.cone := by
  intro a ha x hx
  let c : T → ℝ := fun _ => a
  have hc : Strict c := fun _ => ha
  change p.cone (c*x) = _
  have eq : p.cone c = 1 := by
    rw [cone,dite_eq_left hc]
    change exp (p.reading (state (weight X a ha))) = 1
    rw [p.weight_zero,Real.exp_zero]
  rw [p.cone_law.mul _ hc x hx,eq,one_mul]

theorem cone_add : PositiveCharacters.Tropical p.cone := by
  intro x hx y hy
  have h : Strict (x+y) := fun i => add_pos (hx i) (hy i)
  unfold cone
  rw [dite_eq_left hx,dite_eq_left hy,dite_eq_left h,← Real.exp_monotone.map_max]
  exact Real.exp_le_exp.mpr (p.point_add (restrictLetter X x hx) (restrictLetter X y hy)
    (fun _ => hx _) (fun _ => hy _))

theorem cone_log (v : Letter X) (hv : Strict v.x) : log (p.cone v.x) = p.point v hv := by
  have e : restrictLetter X v.x hv = v := Letter.ext fun i => v.equal _ _ (representative_row X i)
  rw [cone,dite_eq_left hv,Real.log_exp]
  unfold point
  apply congrArg p.reading
  exact relabel_eq (Equiv.refl Unit) (fun i _ => congrArg (fun z => Letter.x z i) e)

end Scale
end RowMaximum