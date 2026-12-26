import ShiftPair

noncomputable section
namespace SlopeSufficiency
open Real Matrix QuantumFlags FlagSlopes FlagSplice FlagConstant FlagMixture FlagCompletion Filter Topology
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
set_option maxHeartbeats 2800000
variable {I O J : Type} [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O] [Fintype J]
  {X Y E : Matrix I I ℂ} {U V : Matrix O O ℂ} {s t h d r a b : ℝ}


variable {p q α δ c γ S β : ℝ} {T : Matrix O O ℂ}

theorem blend_face (hu : U.PosSemidef) (hv : V.PosSemidef) (r : ℝ) :
    InFace (U+V) (blend r U V) := by
  intro A u
  have e : InFace (U+V) U := by rw [add_comm]; exact subface hv hu
  rw [blend,Matrix.mul_add,Matrix.mul_smul,Matrix.mul_smul,e A u,subface hu hv A u,
    smul_zero,smul_zero,add_zero]

omit [DecidableEq O] in
theorem blend_trace (tu : U.trace = 1) (tv : V.trace = 1) (r : ℝ) :
    (blend r U V).trace = 1 := by
  rw [blend,trace_add,trace_smul,trace_smul,tu,tv,← add_smul,sub_add_cancel,one_smul]

theorem Model.upper (a : Model X Y E U V T p q α r δ)
    (tx : X.trace = 1) (ty : Y.trace = 1)
    (hu : U.PosSemidef) (hv : V.PosSemidef) (tu : U.trace = 1) (tv : V.trace = 1)
    (hc : 0 < c) (e : between p q (1+r) 1 (exp c)) (f : between p q (1+r) 1 (exp (-c)))
    (hb : 0 < β) (k : β * (1-r) = α)
    {G : Matrix I I ℂ} (g : Piece X Y G (blend r U V) V)
    (cap : β * exp (-(S*c)) * ‖G‖ + β*(1+r) + 6*r < 1) :
    ∃ γ : ℝ, 0 < γ ∧ γ ≤ r ∧ Nonempty (Seed X Y U V S 1 p q α r δ c γ) := by
  let w := β * exp (-(S*c))
  let H := response E p q 1 (exp (-c))
  let D := pair (w • G) (β • H)
  let A := pair (w • blend r U V) (β • V)
  let B := pair (w • V) ((β*exp (-c)) • V)
  obtain ⟨γ,hγ,b,l⟩ := offset_exists S e (add_pos one_pos a.reserve) a.reserve
  have x : Boundary A V (fun _ => c) S 1 := by
    refine ⟨fun _ _ => ?_,fun h => (one_ne_zero h).elim,fun _ _ => pair_zero tv _⟩
    change (w • blend r U V).trace.re = exp (-(S*c))*(β • V).trace.re
    rw [pair_trace (blend_trace tu tv r),pair_trace tv]
    exact mul_comm _ _
  have y : Boundary B V (fun _ => c) (S-1) 1 := by
    refine ⟨fun _ _ => ?_,fun h => (one_ne_zero h).elim,fun _ _ => pair_zero tv _⟩
    change (w • V).trace.re = exp (-((S-1)*c))*((β*exp (-c)) • V).trace.re
    rw [pair_trace tv,pair_trace tv,mul_left_comm,← exp_add,
      show -((S-1)*c)+ -c = -(S*c) by ring]
  refine ⟨γ,hγ,b,⟨⟨Unit,fun _ => c,D,A,B,fun _ => hc.le,
    fun _ => ⟨g.smul (mul_pos hb (exp_pos _)).le,reset_response a.probe hv tv tx ty f hb⟩,
    ?_,pair_face (blend_face hu hv r) (subface hu hv) w β,
    pair_face (fun _ h => h) (fun _ h => h) w (β*exp (-c)),
    pair_valid x y (Or.inr rfl) (pair_right tu tv k S c) (pair_fixed tv _ _ _ _ _) l a.radius,
    fun _ _ => rfl,x,y⟩⟩⟩
  simpa only [D,w,H,pair,Jet.total,Fintype.sum_unique] using
    total_bound hb g.effect (response_pos a.probe f).2 cap

theorem Model.lower (a : Model X Y E U V T p q α r δ)
    (tx : X.trace = 1) (ty : Y.trace = 1)
    (hu : U.PosSemidef) (hv : V.PosSemidef) (tu : U.trace = 1) (tv : V.trace = 1)
    (hc : 0 < c) (e : between p q (1+r) 1 (exp c))
    (hb : 0 < β) (k : β * (1-r) = α)
    {G : Matrix I I ℂ} (g : Piece X Y G (blend r U V) V)
    (cap : β * exp (-(S*c)) * ‖G‖ + β*(1+r) + 6*r < 1) :
    ∃ γ : ℝ, 0 < γ ∧ γ ≤ r ∧ Nonempty (Seed X Y U V (-S) 0 p q α r δ c γ) := by
  let w := β * exp (-(S*c))
  let H := response E p q 1 (exp c)
  let D := pair (β • H) (w • G)
  let A := pair (β • V) (w • blend r U V)
  let B := pair ((β*exp c) • V) (w • V)
  obtain ⟨γ,hγ,b,l⟩ := offset_exists (-S) e (add_pos one_pos a.reserve) a.reserve
  have x : Boundary A V (fun _ => c) (-S) 0 := by
    refine ⟨fun _ _ => ?_,fun _ _ => pair_zero tv _,fun h => (zero_ne_one h).elim⟩
    change (β • V).trace.re = exp (-(-S*c))*(w • blend r U V).trace.re
    rw [pair_trace (blend_trace tu tv r),pair_trace tv]
    unfold w
    rw [mul_left_comm,← exp_add,neg_mul,neg_neg,add_neg_cancel,exp_zero,mul_one]
  have y : Boundary B V (fun _ => c) (-S-1) 0 := by
    refine ⟨fun _ _ => ?_,fun _ _ => pair_zero tv _,fun h => (zero_ne_one h).elim⟩
    change ((β*exp c) • V).trace.re = exp (-((-S-1)*c))*(w • V).trace.re
    unfold w
    rw [pair_trace tv,pair_trace tv,mul_left_comm,← exp_add,
      show -((-S-1)*c)+ -(S*c) = c by ring]
  refine ⟨γ,hγ,b,⟨⟨Unit,fun _ => c,D,A,B,fun _ => hc.le,
    fun _ => ⟨reset_response a.probe hv tv tx ty e hb,g.smul (mul_pos hb (exp_pos _)).le⟩,
    ?_,pair_face (subface hu hv) (blend_face hu hv r) β w,
    pair_face (fun _ h => h) (fun _ h => h) (β*exp c) w,
    pair_valid x y (Or.inl rfl) (pair_left tu tv k S c) (pair_fixed tv _ _ _ _ _) l a.radius,
    fun _ _ => rfl,x,y⟩⟩⟩
  change (r+r+r+r+r+r) • (1 : Matrix I I ℂ) ≤ 1 - ∑ _ : Unit, (β • H + w • G)
  rw [Fintype.sum_unique,add_comm (β • H)]
  exact total_bound hb g.effect (response_pos a.probe e).2 cap

end SlopeSufficiency
