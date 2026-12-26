import TwinPinOrder
noncomputable section
namespace TwinPin
open PinnedRates.Faithful AnchorRates
open scoped NNReal
set_option maxHeartbeats 1500000
variable {U x y z : Space} {k j : ℕ}

variable {A : Type 1} [CommRing A] [Algebra ℝ A]
def Reserve (U : Space) := ∃ a : ℝ≥0, 0 < a ∧ Rel (U^3 + a • (1:Space)) ((1+a) • U)

variable (d : Frame U A) (nu : N U)

theorem shift_bound (h : Reserve U) (k : ℕ) : ∃ c : ℝ, 0 ≤ c ∧
    good d (c • (1 - shift d nu ^ 2) - (1 - shift d nu ^ k)) := by
  obtain ⟨a,p,r⟩ := h
  obtain ⟨b,pb,m⟩ := shift_bound_aux d nu p r
  let u := shift d nu
  let e := 1-u^2
  have t : good d (b • e - e*u) := by
    convert good_add d m (good_unit d nu) using 1
    unfold e u
    ring
  have o : good d (e - (1-u)) := by
    have g : good d ((1-u)*u) := good_mul d (good_unit d nu) (cover_one nu 1)
    convert g using 1
    unfold e
    ring
  induction k with
  | zero => exact ⟨0,le_rfl,by simpa using good_zero d⟩
  | succ k ih =>
    obtain ⟨c,pc,m⟩ := ih
    refine ⟨c*b+1,by positivity,?_⟩
    have q := good_add d (good_mul d m (cover_one nu 1))
      (good_add d (good_smul d pc t) o)
    change good d ((c*b+1) • e - (1-u^(k+1)))
    change good d ((c • e - (1-u^k))*u + (c • (b • e - e*u) + (e - (1-u)))) at q
    convert q using 1
    rw [add_smul,one_smul,mul_smul,sub_mul (c • e),smul_mul_assoc c e,smul_sub c (b • e),pow_succ u k,
        sub_mul 1 (u^k),one_mul]
    abel

theorem order_bound (h : Reserve U) (v : slice d) : ∃ c : ℝ, 0 ≤ c ∧
    good d (c • (1 - shift d nu ^ 2) - v.val) := by
  obtain ⟨k,x,y,a,b,eq⟩ := at_span d v.val
  have same (i : Fin 2) : mass i x = mass i y := by
    have p : d.ν i v.val = 0 := by
      fin_cases i
      · exact v.property.1
      · exact v.property.2
    rw [eq,map_sub,atLayer,atLayer,d.eval,d.eval] at p
    exact sub_eq_zero.mp p
  obtain ⟨r,t⟩ := cover_top nu a same
  have g := valid d (covers_add (covers_scale (covers_base U k) r) b)
    (covers_add (covers_scale (cover_one nu k) r) a) t
  rw [at_add d (covers_scale (covers_base U k) r) b,at_add d (covers_scale (cover_one nu k) r) a,
    at_scale d (covers_base U k) r,at_scale d (cover_one nu k) r, at_base,shift_power d nu k] at g
  obtain ⟨c,pc,u⟩ := shift_bound d nu h k
  have q := good_add d (good_smul d r.coe_nonneg u) g
  refine ⟨(r:ℝ)*c,mul_nonneg r.coe_nonneg pc,?_⟩
  rw [eq,mul_smul]
  convert q using 1
  rw [smul_sub (r:ℝ) (c • _),smul_sub (r:ℝ) (1:A)]
  abel

theorem limited (h : Reserve U) (v : slice d)
    (fail : ¬ good d v.val) :
    OrderBase (ordered d) (⟨1 - shift d nu ^ 2, in_slice d (good_shift d nu 2)⟩ : slice d) := by
  refine ⟨good_zero d,fun p q => good_add d p q,fun p q => good_smul d p q,
    good_shift d nu 2,?_,?_⟩
  · intro p
    obtain ⟨c,pc,u⟩ := order_bound d nu h (-v)
    apply fail
    change good d (-(1 - shift d nu ^ 2)) at p
    have b := good_add d u (good_smul d pc p)
    change good d (c • (1 - shift d nu ^ 2) - -v.val + c • -(1 - shift d nu ^ 2)) at b
    rw [sub_neg_eq_add, smul_neg,add_comm,← add_assoc,neg_add_cancel,zero_add] at b
    exact b
  · intro w
    obtain ⟨c,_,u⟩ := order_bound d nu h w
    exact ⟨c,u⟩

end TwinPin
#print axioms TwinPin.Reserve
#print axioms TwinPin.shift_bound
#print axioms TwinPin.order_bound
#print axioms TwinPin.limited