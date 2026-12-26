import MaximumCone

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

variable [Fintype T] {i : T} {w : Weights T} {q : ℝ}

def Formula (i : T) (w : Weights T) (q : ℝ) :=
  ∀ v : Letter X, ∀ hv : Strict v.x,
    p.point v hv = q * (log (v.x i) - meanLog w v.x)

omit [Fintype T] in
theorem level_le (v : Letter X) : p.level v ≤ p.level (fill v) := by
  have h := p.level_mul (cut v) (fill v)
  rwa [p.level_cut,zero_add,cut_fill] at h

theorem parameters {Y : Table T} (hy : Y ∈ domain X) (h : 0 < p.reading (lift X Y hy)) :
    ∃ (i : T) (w : Weights T) (q : ℝ), 0 < q ∧ w.w i = 0 ∧ p.Formula i w q := by
  rcases PositiveCharacters.tropical_weights p.cone_law p.cone_degree p.cone_add
    with tr|⟨i,q,w,a,b,c,e,r⟩
  · exfalso
    apply h.not_ge
    refine (p.cap le_rfl (embed Y hy)).mpr ?_
    intro j
    refine (p.level_le _).trans ?_
    rw [p.level_point _ (fill_strict _),← p.cone_log,tr _ (fill_strict _),Real.log_one,max_self]
  exact ⟨i,⟨w,b,c⟩,q,a,e,fun v hv => (p.cone_log v hv).symm.trans (r _ hv)⟩

theorem on_support (hq : 0 < q) (law : p.Formula i w q) {v : Letter X} (hi : v.x i ≠ 0) :
    ∀ j, w.w j ≠ 0 → v.x j ≠ 0 := by
  have h : p.level (probe v) ≤ 0 := by
    have a := p.level_add 1 (cut v)
    rwa [p.level_one,p.level_cut,max_self] at a
  rw [p.level_point _ (probe_strict v),law,probe_on hi] at h
  apply probe_rigid
  exact le_antisymm (probe_interval w v).2
    (sub_nonpos.mp (nonpos_of_mul_nonpos_right (max_le_iff.mp h).2 hq))

theorem admitted (hx : shared X) (hq : 0 < q) (law : p.Formula i w q) :
    admits i w X := by
  intro j hj a ha
  exact p.on_support hq law (v := atIndex (embed X (domain_origin hx)) a) ha j hj

theorem upper_absent (hq : 0 < q) (law : p.Formula i w q) {v : Letter X} (hi : v.x i = 0) :
    p.level v ≤ 0 := by
  obtain ⟨k,_,hk⟩ := Finset.exists_min_image Finset.univ (fill v).x
    ⟨i,Finset.mem_univ i⟩
  let c := (fill v).x k
  have hc : 0 < c := fill_strict v k
  let y : Letter X := {
    x := fun j => if v.x j = 0 then c else v.x j
    nn := fun j => by split; exact hc.le; exact v.nn j
    equal := fun j l e => by simp only [v.equal j l e]
    inc := fun _ _ _ _ => by split; exact hc.ne'; assumption }
  have ly (j : T) : c ≤ y.x j := by
    by_cases e : v.x j = 0
    · simp [y,e]
    simpa only [c,y,fill,ite_eq_right e] using hk j (Finset.mem_univ j)
  have pos : Strict y.x := fun j => hc.trans_le (ly j)
  have e : cut v * y = v := by
    ext j
    by_cases a : v.x j = 0 <;> simp [cut,y,a]
  have l : log (y.x i) ≤ meanLog w y.x := by
    rw [show y.x i = c by simp [y,hi]]
    calc
      _ = ∑ j, w.w j * log c := by rw [← Finset.sum_mul,w.norm,one_mul]
      _ ≤ _ := Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left
        (Real.log_le_log hc (ly j)) (w.pos j)
  have b := p.level_mul (cut v) y
  rw [e,p.level_cut,zero_add,p.level_point _ pos,law] at b
  exact b.trans (max_le le_rfl (mul_nonpos_of_nonneg_of_nonpos hq.le (sub_nonpos.mpr l)))

end Scale
end RowMaximum