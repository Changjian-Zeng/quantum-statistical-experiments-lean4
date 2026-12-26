import SinglePinRecover

noncomputable section
namespace PinnedRates
open Matrix QuantumCommon QCert BlockDiagMemory RegularBridge WindowBridge WordFixed AnchorLift
open AnchorRates Real Filter
open JointGrid (OpenPowers Packet Full blockChart)
open scoped MatrixOrder ComplexOrder Kronecker NNReal
set_option maxHeartbeats 2400000

variable {I G : Type} [Fintype I] [DecidableEq I] [Fintype G] [DecidableEq G]
    {Z : Fin 2 → Sq I} {Y : Fin 2 → Sq G} {k k₀ a b : ℕ} {r R : ℝ}

open JointLift JointGrid
variable {X M H : Sq I} {A : Sq G} {s : ℝ} {Φ : CPTPMap G I}

variable {W : I → Sq G} {F E : Type} [Fintype E]

theorem pin_mass_product (hm : M.PosDef) (s t : ℝ) :
    massPower M s * massPower M t = massPower M (s+t) := by
  obtain ⟨P,m,p,pm,em⟩ := mass_spectrum hm
  rw [← em,mass_power p pm,mass_power p pm,mass_power p pm,spectral_mul p]
  exact congrArg (binEval P) (funext (fun i => (rpow_add (pm i) _ _).symm))

theorem pin_half (hp : X.PosSemidef) : massPower (X*X) (1/2) = X := by
  obtain ⟨P,x,p,_,px,ex⟩ := unit_spectrum hp
  rw [← ex,spectral_mul p,mass_eval p (fun i => mul_nonneg (px i) (px i))]
  apply congrArg (binEval P)
  funext i
  rw [← sq,← Real.sqrt_eq_rpow,Real.sqrt_sq (px i)]

theorem pin_half_weight (hm : M.PosDef) (hx : X.PosSemidef)
    (c : M*X = X*M) (s : ℝ) :
    (massPower M (s/2) * X).PosSemidef ∧
    massPower M s * (X * X) =
      (massPower M (s/2) * X) * (massPower M (s/2) * X) := by
  constructor
  · obtain ⟨P,m,x,p,_,pm,px,em,ex⟩ := joint_spectrum hm hx c
    rw [← em,← ex,mass_power p pm,spectral_mul p]
    exact Matrix.posSemidef_sum _ fun i _ =>
      (atAngle_proj_pos (p.herm i) (p.idem i)).smul
        (mul_nonneg (rpow_nonneg (pm i).le _) (px i))
  · rw [Matrix.mul_assoc _ X (massPower M _ * X), ← Matrix.mul_assoc X,
      ← RegularBridge.mass_commute hm c, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      ← Matrix.mul_assoc,pin_mass_product hm,add_halves]

theorem pin_intertwine (hm : M.PosDef) (hx : X.PosSemidef)
    (c : M*X = X*M) (ha : A.PosSemidef) {V : Matrix I G ℂ}
    (act : V * (A * A) = massPower M s * (X * X) * V) :
    V*A = (massPower M (s/2)*X) * V := by
  obtain ⟨h,e⟩ := pin_half_weight hm hx c s
  rw [e] at act
  have f := mass_intertwine (by simpa only [ha.isHermitian.eq] using
      Matrix.posSemidef_self_mul_conjTranspose A)
    (by simpa only [h.isHermitian.eq] using
      Matrix.posSemidef_self_mul_conjTranspose (massPower M (s/2)*X)) act (1/2)
  rwa [pin_half ha,pin_half h] at f

variable {V : E → Matrix I G ℂ} {Ψ : CPTPMap I G}

theorem pin_center_covariance (hm : M.PosDef) (hx : X.PosSemidef)
    (c : M*X = X*M) (ha : A.PosSemidef)
    (act : ∀ i, V i * (A * A) = massPower M s * (X * X) * V i)
    (apply : ∀ T, Φ.apply T = ∑ i, V i * T * (V i)ᴴ)
    (comm : ∀ T, M * Φ.apply T = Φ.apply T * M) (P : Sq G) :
    Φ.apply (A * P * A) = massPower M s * (X * Φ.apply P * X) := by
  let B := massPower M (s/2)*X
  have b (i : E) : V i * A = B * V i := pin_intertwine hm hx c ha (act i)
  have bh : Bᴴ = B := (pin_half_weight hm hx c s).1.isHermitian.eq
  have a : Φ.apply (A * P * A) = B * Φ.apply P * B := by
    conv_lhs => rw [show A * P * A = A * P * Aᴴ by rw [ha.isHermitian.eq]]
    conv_rhs => rw [show B * Φ.apply P * B = B * Φ.apply P * Bᴴ by rw [bh]]
    rw [apply,apply,Matrix.mul_sum,Matrix.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_assoc _ Aᴴ, ← conjTranspose_mul, b,conjTranspose_mul]
    simp only [Matrix.mul_assoc]
  rw [a]
  have e : X * Φ.apply P * B = massPower M (s/2) * (X * Φ.apply P * X) := by
    unfold B
    rw [← Matrix.mul_assoc _ (massPower M _), Matrix.mul_assoc X,
      ← RegularBridge.mass_commute hm (comm _), ← Matrix.mul_assoc X,
      ← RegularBridge.mass_commute hm c]
    simp only [Matrix.mul_assoc]
  rw [show B * Φ.apply P * B = massPower M (s/2) * (X * Φ.apply P * B) by
    simp only [B,Matrix.mul_assoc], e, ← Matrix.mul_assoc,pin_mass_product hm,add_halves]


end PinnedRates
#print axioms PinnedRates.pin_mass_product
#print axioms PinnedRates.pin_half
#print axioms PinnedRates.pin_half_weight
#print axioms PinnedRates.pin_intertwine
#print axioms PinnedRates.pin_center_covariance