import AnglePower
import AngleFinite

noncomputable section
namespace AngleExtension
open Matrix QuantumFlags FlagSlopes FlagCompletion FlagAngles FlagMixture FlagPowers Real
open scoped ComplexOrder MatrixOrder Kronecker
set_option maxHeartbeats 1750000

variable {I O : Type} [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O]
  {X Y : Matrix I I ℂ} {S T U V G H : Matrix O O ℂ} {s C : ℝ}

variable {Z : Matrix O O ℂ} {R : Type} [Fintype R]

omit [DecidableEq I] in
theorem shape {K : R → Matrix (Bool × O) (I × Bool) ℂ}
    {x : Bool → ℂ} (hx : X.PosSemidef)
    (h : applyFamily K (X ⊗ₖ ray x) = ray north ⊗ₖ V)
    (f : Factors U Z S G) (b : V ≤ U) :
    ∃ A : R → Matrix O O ℂ, (∀ r, (A r).PosSemidef) ∧
      (∀ r, lands U north (branch X x (K r))) ∧
      (∀ r, branch X x (K r) = ray north ⊗ₖ (S * A r * Sᴴ)) ∧
      ∑ r, A r = G * V * Gᴴ := by
  let P := rayOut O north
  let B := fun r => Pᴴ * branch X x (K r) * P
  have iso : Pᴴ * P = 1 := by unfold P; rw [rayOut_inner,north_unit,one_smul]
  have a (r) : branch X x (K r) = ray north ⊗ₖ B r ∧ (B r).PosSemidef ∧ B r ≤ U := by
    have p := hx.kronecker (posSemidef_vecMulVec_self_star x)
    have t : branch X x (K r) ≤ applyFamily K (X ⊗ₖ ray x) := Finset.single_le_sum
      (fun i _ => (p.mul_mul_conjTranspose_same (K i)).nonneg) (Finset.mem_univ r)
    rw [h,← FlagAngles.expand] at t
    have e := conjugate_order _ _ b P
    have u : branch X x (K r) ≤ (1 : ℝ) • (P*U*Pᴴ) := by rw [one_smul]; exact t.trans e
    obtain ⟨w,l,k⟩ := corner (p.mul_mul_conjTranspose_same (K r)) P iso u
    rw [one_smul] at k
    change branch X x (K r) = P * B r * Pᴴ at w
    unfold P at w
    rw [FlagAngles.expand] at w
    exact ⟨w,l,k⟩
  have z : ∑ r, B r = V := by
    have e := congrArg (fun M => Pᴴ * M * P) h
    rw [← FlagAngles.expand] at e
    change Pᴴ * applyFamily K _ * P = Pᴴ * (P * V * Pᴴ) * P at e
    rw [← Matrix.mul_assoc Pᴴ (P * V),← Matrix.mul_assoc Pᴴ P,iso,Matrix.one_mul,
      Matrix.mul_assoc V,iso,Matrix.mul_one,applyFamily,Matrix.mul_sum,Matrix.sum_mul] at e
    exact e
  refine ⟨fun r => G*B r*Gᴴ,fun r => (a r).2.1.mul_mul_conjTranspose_same _,fun r =>
    ⟨B r,1,(a r).2.1,one_pos,by rw [one_smul]; exact (a r).2.2,(a r).1⟩,fun r => ?_,?_⟩
  · rw [f.recover (a r).2.1 (c := 1) zero_le_one (by rw [one_smul]; exact (a r).2.2)]
    exact (a r).1
  rw [← Matrix.sum_mul,← Matrix.mul_sum,z]

theorem prepare_state (hv : V.PosSemidef) (tx : X.trace = 1)
    {x : Bool → ℂ} (h : rayInner x x = 1) :
    applyFamily (send (1 : Matrix I I ℂ) V) (X ⊗ₖ ray x) = ray north ⊗ₖ V := by
  rw [send,reset_action (A := ray north ⊗ₖ V)
    ((PosSemidef.one : (1:Matrix I I ℂ).PosSemidef).kronecker PosSemidef.one)
    ((posSemidef_vecMulVec_self_star _).kronecker hv),one_kronecker_one,
    Matrix.mul_one,trace_kronecker,tx,ray_trace h,one_mul,one_smul]

theorem to_unit (hx : X.PosSemidef) (hy : Y.PosSemidef) (tx : X.trace = 1) (ty : Y.trace = 1)
    (hu : U.PosSemidef) (hv : V.PosSemidef) (tv : V.trace = 1)
    (f : Factors (U+V) Z S G) (g : Factors V V T H) (x : Disk) (d : ℝ) :
    ∃ u : Trial X Y S T, u.src = x ∧ (∀ i, u.dst i = 1) ∧ (∀ i, u.move i = d) ∧
      (∑ i, u.A i) = G * V * Gᴴ ∧ (∑ i, u.B i) = H * V * Hᴴ := by
  let K := send (1 : Matrix I I ℂ) V
  have t : ∑ r, (K r)ᴴ * K r = 1 := by unfold K; rw [send_gram PosSemidef.one hv tv,one_kronecker_one]
  obtain ⟨A,a,l,p,j⟩ := shape hx (prepare_state hv tx north_unit) f (le_add_of_nonneg_left hu.nonneg)
  obtain ⟨B,b,r,q,k⟩ := shape hy (prepare_state hv ty (south_unit x.small)) g le_rfl
  exact ⟨⟨_,_,x,fun _ => 1,fun _ => d,A,B,a,b,
    fun c => transported hx hy tx tv north _ (fun _ => north) (fun _ => north) K north_unit
      (south_unit x.small) (fun _ => north_unit) (fun _ => north_unit) t l r _ _ p q c x
      (fun _ => 1) (FlagPowers.pair _).symm (fun _ => north_unit.symm)⟩,
      rfl,fun _ => rfl,fun _ => rfl,j,k⟩

theorem to_unit_flow {u : Trial X Y S T} {d : ℝ}
    (a : ∀ i, u.dst i = 1) (b : ∀ i, u.move i = d) (F : Signal O) :
    flow s C u F = exp (s*d)*((F 1).1*(∑ i, u.A i)).trace.re +
      exp ((s-1)*d)*((F 1).2*(∑ i, u.B i)).trace.re - C*mass u.src F := by
  simp only [flow_apply,a,b,Finset.sum_add_distrib,trace_sum,Complex.re_sum,Finset.mul_sum]

theorem anchor_exists (hx : X.PosSemidef) (hy : Y.PosSemidef) (tx : X.trace = 1) (ty : Y.trace = 1)
    (hu : U.PosSemidef) (hv : V.PosSemidef) (tv : V.trace = 1)
    (f : Factors (U+V) Z S G) (g : Factors V V T H) (s : ℝ) (c : 1 < C) :
    ∃ M : ℝ, Nonempty (Anchor X Y S T s C M) := by
  choose u a b d e l using fun x => to_unit hx hy tx ty hu hv tv f g x 0
  let M := max (G*V*Gᴴ).trace.re 1
  have m : G*V*Gᴴ ≤ M • (1 : Matrix O O ℂ) :=
    trace_bound (hv.mul_mul_conjTranspose_same _) (le_max_left _ _)
  refine ⟨M,⟨u,a,b,?_⟩⟩
  intro x F p h
  rw [to_unit_flow (b x) (d x),e,l,a,mul_zero,mul_zero,exp_zero,one_mul,one_mul,sub_nonneg] at h
  have i := trace_mono (p 1).1.posSemidef m
  rw [Matrix.mul_smul,Matrix.mul_one,trace_smul,Complex.real_smul,Complex.re_ofReal_mul] at i
  have j := trace_mono (p 1).2.posSemidef g.contract
  rw [Matrix.mul_one] at j
  have t := (Complex.nonneg_iff.mp (p 1).2.posSemidef.trace_nonneg).1
  rw [mass_apply 1,mul_add]
  exact ((le_mul_of_one_le_left (mass_pos p x) c.le).trans h).trans
    (add_le_add i (j.trans (le_mul_of_one_le_left t (le_max_right _ _))))

theorem endpoint (hx : X.PosSemidef) (hy : Y.PosSemidef) (tx : X.trace = 1) (ty : Y.trace = 1)
    (hu : U.PosSemidef) (hv : V.PosSemidef) (tv : V.trace = 1)
    (f : Factors (U+V) Z S G) (g : Factors V V T H) (c : 1 < C) :
    ¬ (sectionSet X Y S T 1 C).Nonempty := by
  rintro ⟨F,p,w,h⟩
  have i := (Complex.nonneg_iff.mp (trace_product (p 1).1.posSemidef
    (hv.mul_mul_conjTranspose_same G))).1
  have j := trace_mono (p 1).2.posSemidef g.contract
  rw [Matrix.mul_one] at j
  obtain ⟨d,k⟩ := arbitrary_small one_ne_zero i (half_pos (sub_pos.mpr c))
  obtain ⟨u,a,b,r,v,z⟩ := to_unit hx hy tx ty hu hv tv f g 1 d
  have t := h u
  rw [to_unit_flow b r,v,z,a,w,mul_one,sub_self,zero_mul,exp_zero,one_mul] at t
  rw [one_mul] at k
  rw [mass_apply] at w
  linarith only [w,t,k,c,j,(Complex.nonneg_iff.mp (p 1).1.posSemidef.trace_nonneg).1]

end AngleExtension
