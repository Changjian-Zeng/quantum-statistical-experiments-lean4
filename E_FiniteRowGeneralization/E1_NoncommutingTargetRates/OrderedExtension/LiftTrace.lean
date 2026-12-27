import PacketStates

noncomputable section
namespace PacketSystems.Lift
open Matrix QCert QuantumCommon BlockDiagMemory
open scoped MatrixOrder ComplexOrder Kronecker Classical
set_option maxHeartbeats 2500000
variable {T : Type} {X : States T}

def observed (a : Input T) (i : T) : ℝ := (a.val.val i).trace.re

theorem trace_real (a : Input T) (i : T) :
    (a.val.val i).trace = (observed a i : ℂ) :=
  Complex.ext rfl (Complex.nonneg_iff.mp (a.val.hp i).posSemidef.trace_nonneg).2.symm

theorem observed_eq {a b : Input T} (h : prior a b) : observed a = observed b := by
  obtain ⟨Φ,hΦ⟩ := h
  funext i
  rw [observed,observed,← hΦ,Φ.apply_trace]

def totalMass (A : System T) : T → ℝ :=
  Quotient.lift (s := same T) observed (fun _ _ h => observed_eq h.1) A

theorem reaches_total {A B : System T} (h : reaches A B) : totalMass A = totalMass B := by
  revert h
  exact Quotient.inductionOn₂ A B fun _ _ h => observed_eq h

theorem total_pos (A : System T) (i : T) : 0 < totalMass A i := by
  obtain ⟨a,rfl⟩ := state_surj T A
  let : Nonempty a.val.D := a.property
  exact (Complex.pos_iff.mp (a.val.hp i).trace_pos).1

theorem total_prod (A B : System T) : totalMass (A*B) = totalMass A * totalMass B := by
  obtain ⟨a,rfl⟩ := state_surj T A
  obtain ⟨b,rfl⟩ := state_surj T B
  funext i
  change (a.val.val i ⊗ₖ b.val.val i).trace.re = observed a i * observed b i
  rw [trace_kronecker,trace_real,trace_real,← Complex.ofReal_mul,Complex.ofReal_re]

theorem total_sum (A B : System T) : totalMass (A+B) = totalMass A + totalMass B := by
  obtain ⟨a,rfl⟩ := state_surj T A
  obtain ⟨b,rfl⟩ := state_surj T B
  funext i
  change (Matrix.fromBlocks (a.val.val i) 0 0 (b.val.val i)).trace.re = observed a i + observed b i
  simp [Matrix.trace,Fintype.sum_sum_type,observed]

theorem total_lift (A : States T) : totalMass (mass A) = 1 := by
  funext i
  change (A.val.val.val i).trace.re = 1
  rw [A.property,Complex.one_re]

theorem total_one (T : Type) : totalMass (1 : System T) = 1 := total_lift (pureUnit T)

def ray (a : T → ℝ) (ha : ∀ i, 0 < a i) : Input T :=
  ⟨{ D := Unit, val := fun i => a i • (1 : Sq Unit), hp := fun i => Matrix.PosDef.one.smul (ha i) },
   inferInstanceAs (Nonempty Unit)⟩

theorem total_ray (s : T → ℝ) (hp : ∀ i, 0 < s i) : totalMass (state (ray s hp)) = s := by
  funext i
  change (s i • (1 : Sq Unit)).trace.re = s i
  simp [Matrix.trace_smul,Complex.real_smul]

theorem ray_mul (a b : T → ℝ) (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i) :
    state (ray a ha) * state (ray b hb) =
      state (ray (a*b) (fun i => mul_pos (ha i) (hb i))) := by
  rw [← state_join]
  let e : Unit × Unit ≃ Unit := Equiv.prodPUnit Unit
  refine relabel_eq e fun i => ?_
  change (((a i * b i) • (1 : Sq Unit)).submatrix e e) =
    (a i • (1 : Sq Unit)) ⊗ₖ (b i • (1 : Sq Unit))
  rw [smul_kronecker,kronecker_smul,smul_smul,one_kronecker_one,submatrix_smul]
  change (a i * b i) • ((1 : Sq Unit).submatrix e e) = _
  rw [submatrix_one_equiv]

theorem ray_one : state (ray (1:T → ℝ) (fun _ => one_pos)) = 1 := by
  rw [← state_atom]
  refine relabel_eq (Equiv.refl Unit) fun i => ?_
  change (1 : Sq Unit) = (1:ℝ) • (1 : Sq Unit)
  rw [one_smul]

def density (A : System T) := state (ray (totalMass A) (total_pos A))
def inverse (A : System T) := state (ray (fun i => (totalMass A i)⁻¹)
  (fun i => inv_pos.mpr (total_pos A i)))

theorem total_density (A : System T) : totalMass (density A) = totalMass A := total_ray _ _

theorem ray_eq {s t : T → ℝ} {hs : ∀ i, 0 < s i} {ht : ∀ i, 0 < t i}
    (h : s = t) : state (ray s hs) = state (ray t ht) := by subst t; rfl

theorem inverse_density (A : System T) : inverse A * density A = 1 := by
  rw [inverse,density,ray_mul,← ray_one]
  exact ray_eq (funext fun i => inv_mul_cancel₀ (total_pos A i).ne')

theorem inverse_eq {A B : System T} (h : totalMass A = totalMass B) : inverse A = inverse B := by
  exact ray_eq (funext fun i => congrArg Inv.inv (congrFun h i))

theorem inverse_one {A : System T} (h : totalMass A = 1) : inverse A = 1 := by
  rw [inverse,← ray_one]
  apply ray_eq
  funext i
  simp [h]

theorem inverse_prod (A B : System T) : inverse (A*B) = inverse A * inverse B := by
  rw [inverse,inverse,inverse,ray_mul]
  apply ray_eq
  funext i
  simp [total_prod,mul_comm]

theorem as_record {A : System T} (h : totalMass A = 1) : ∃ Y : States T, A = mass Y := by
  obtain ⟨a,rfl⟩ := state_surj T A
  refine ⟨⟨a,fun i => ?_⟩,rfl⟩
  have hi : observed a i = 1 := congrFun h i
  rw [trace_real,hi,Complex.ofReal_one]

theorem normal_record (A : System T) : ∃ Y : States T, inverse A * A = mass Y := by
  apply as_record
  rw [total_prod,← total_density A,← total_prod,inverse_density,total_one]

end PacketSystems.Lift
