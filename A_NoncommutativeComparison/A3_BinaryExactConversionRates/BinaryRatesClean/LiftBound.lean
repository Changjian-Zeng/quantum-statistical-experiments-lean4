import LiftDefs
import SignedReady
import AnchorFill

noncomputable section
namespace AnchorLift
open Matrix MeasureTheory Filter Topology Set
open scoped MatrixOrder ComplexOrder ENNReal NNReal BigOperators
set_option maxHeartbeats 5000000

open Matrix QuantumCommon QCert BlockDiagMemory WordFixed RegularBridge WindowBridge
open ConsumerShift ConsumerColumn ConsumerResolvent TernaryLift Real
open scoped Kronecker

variable {I G : Type} [Fintype I] [DecidableEq I] [Fintype G] [DecidableEq G]
    {Z : Fin 2 → Sq I} {Y : Fin 2 → Sq G} {n : ℕ} {h g t : ℝ}

variable {F : Type} [Fintype F] [DecidableEq F]
    {A : Sq I} {B : Sq G} {J : Matrix I F ℂ} {V : Matrix G F ℂ} {C δ : ℝ}

omit [Fintype I] [DecidableEq I] [DecidableEq F] in
theorem rect_carry (J : Matrix I F ℂ) (X : Sq F) (k : ℕ) :
    rect J k * tensorPowerMat X k * (rect J k)ᴴ = tensorPowerMat (J * X * Jᴴ) k := by
  change rect J k * rect X k * (rect J k)ᴴ = rect (J * X * Jᴴ) k
  rw [rect_star,rect_mul,rect_mul]

theorem charge_rows (u : CPTPMap I G) (A M : Sq I) (B N : Sq G)
    (ht : 0 ≤ t) (p : u.apply M = N) (e : u.apply A ≤ exp t • B) :
    FcAt ![A,M] ![B,N] {1} t := by
  refine ⟨ht,u,fun i => (loewnerLE_iff_le _ _).mpr ?_⟩
  fin_cases i
  · simp only [fcMass,Finset.mem_singleton,Complex.coe_smul]
    have a := smul_le_smul_of_nonneg_left e (exp_pos (-t)).le
    rwa [smul_smul, ← exp_add, neg_add_cancel, exp_zero, one_smul] at a
  · simp [fcMass,p]

theorem lift_cost (X : Sq F) (h : SpectralSupport A B J V C t)
    (ha : IsQuantumState A) (hb : IsQuantumState B)
    (hj : Jᴴ * J = 1) (hv : Vᴴ * V = 1) (ht : 0 ≤ t) (q : 0 < δ) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ k : ℕ, FcAt (fcBlock ![A,J*X*Jᴴ] k) (fcBlock ![B,V*X*Vᴴ] k)
      {1} (k*δ + 2*R + k*t) := by
  obtain ⟨R,r,f⟩ := signed_estimate h ha hj hv q
  refine ⟨R,r,fun k => ?_⟩
  obtain ⟨U,e,b,d⟩ := f k
  have z : 0 ≤ (k:ℝ)*δ + 2*R + k*t := by positivity
  have a := fcBlock_state (X := fun _ => A) (fun _ => ha) k 0
  have w := fcBlock_state (X := fun _ => B) (fun _ => hb) k 0
  obtain ⟨Φ,l,v⟩ := fill_anchor (tensorPowerMat A k) (tensorPowerMat B k)
    (tensorPowerMat X k) (rect J k) (rect V k) U a w (rect_iso hj k) (rect_iso hv k)
    (Real.one_le_exp_iff.mpr z) e b d
  rw [rect_carry,rect_carry] at l
  have c := charge_rows Φ _ _ _ _ z l v
  have y (W : Type) (T D : Sq W) : fcBlock ![T,D] k = ![tensorPowerMat T k,tensorPowerMat D k] := by
    funext i
    fin_cases i <;> rfl
  rw [y,y]
  exact c

end AnchorLift
#print axioms AnchorLift.rect_carry
#print axioms AnchorLift.charge_rows
#print axioms AnchorLift.lift_cost
