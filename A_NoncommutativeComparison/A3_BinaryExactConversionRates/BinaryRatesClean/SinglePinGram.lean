import SinglePinColumns
import PositiveOrder

noncomputable section
namespace PinnedRates
open Matrix QuantumCommon QCert BlockDiagMemory RegularBridge WindowBridge WordFixed AnchorLift
open AnchorRates Real Filter
open JointGrid (OpenPowers Packet Full blockChart)
open scoped MatrixOrder ComplexOrder Kronecker NNReal
set_option maxHeartbeats 2400000

variable {I G : Type} [Fintype I] [DecidableEq I] [Fintype G] [DecidableEq G]
    {Z : Fin 2 → Sq I} {Y : Fin 2 → Sq G} {k k₀ a b : ℕ} {r R : ℝ}

open JointGrid SingleSign
variable {J E : Type} [Fintype J] [DecidableEq J] [Fintype E] [DecidableEq E]
    {V : Matrix G I ℂ} {A : Sq I} {T : Sq (J × I)} {s t c : ℝ}

theorem pin_gauge_gram (hu : s < 1) (B : Matrix G I ℂ) :
    gauge s (B * Bᴴ) = gauge s (Bᴴ * B) := by
  have a := Matrix.posSemidef_self_mul_conjTranspose B
  have b := Matrix.posSemidef_conjTranspose_mul_self B
  have e : Bᴴ * (B * Bᴴ) = (Bᴴ * B) * Bᴴ := (Matrix.mul_assoc _ _ _).symm
  have p := inv_pos.mpr (sub_pos.mpr hu)
  rw [JointGrid.gauge,JointGrid.gauge,← mass_step_pos a p, Matrix.mul_assoc,
    mass_intertwine a b e, ← Matrix.mul_assoc, Matrix.trace_mul_cycle,mass_step_pos b p]

theorem pin_gauge_right (hu : s < 1) (ht : T.PosSemidef) (V : Matrix G I ℂ) :
    let W := (1:Sq J) ⊗ₖ V
    gauge s (W * T * Wᴴ) =
      gauge s ((CFC.sqrt T)ᴴ * ((1:Sq J) ⊗ₖ (Vᴴ*V)) * CFC.sqrt T) := by
  intro W
  have e : W * T * Wᴴ = (W * CFC.sqrt T) * (W * CFC.sqrt T)ᴴ := by
    rw [conjTranspose_mul,(CFC.sqrt_nonneg T).posSemidef.isHermitian.eq,
      Matrix.mul_assoc W (CFC.sqrt T),← Matrix.mul_assoc (CFC.sqrt T),CFC.sqrt_mul_sqrt_self T ht.nonneg]
    exact Matrix.mul_assoc _ _ _
  have g : Wᴴ * W = (1:Sq J) ⊗ₖ (Vᴴ*V) := by
    simp only [W,conjTranspose_kronecker,conjTranspose_one,← mul_kronecker_mul,Matrix.one_mul]
  rw [e,pin_gauge_gram hu,conjTranspose_mul,← Matrix.mul_assoc,
    Matrix.mul_assoc _ Wᴴ,g]

theorem pin_amp_order {B A : Sq I} (h : A ≤ B) :
    (1:Sq J) ⊗ₖ A ≤ (1:Sq J) ⊗ₖ B := by
  have k (U V : Sq I) : (1:Sq J) ⊗ₖ (U-V) = (1:Sq J) ⊗ₖ U - (1:Sq J) ⊗ₖ V := by
    ext ⟨i,j⟩ ⟨u,v⟩ : 1
    simp only [kronecker_apply,Matrix.sub_apply,mul_sub]
  rw [Matrix.le_iff,← k]
  exact Matrix.PosSemidef.one.kronecker (Matrix.le_iff.mp h)

theorem pin_signed_gram (hu : s < 1) (ht : T.PosSemidef) (hc : 0 ≤ c)
    (hp : 0 < s → c • (Vᴴ*V) ≤ Aᴴ*A) (hn : s < 0 → Aᴴ*A ≤ c • (Vᴴ*V)) :
    let W := (1:Sq J) ⊗ₖ V
    let U := (1:Sq J) ⊗ₖ A
    Signed s (c * gauge s (W*T*Wᴴ)) (gauge s (U*T*Uᴴ)) := by
  intro W U
  have p {B : Sq I} (hb : B.PosSemidef) :=
    (Matrix.PosSemidef.one.kronecker hb).conjTranspose_mul_mul_same (CFC.sqrt T)
  have h {B D : Sq I} (l : B ≤ D) :
      (CFC.sqrt T)ᴴ * ((1:Sq J) ⊗ₖ B) * CFC.sqrt T ≤
      (CFC.sqrt T)ᴴ * ((1:Sq J) ⊗ₖ D) * CFC.sqrt T := by
    rw [Matrix.le_iff,← Matrix.sub_mul,← Matrix.mul_sub]
    exact (Matrix.le_iff.mp (pin_amp_order l)).conjTranspose_mul_mul_same _
  have a := Matrix.posSemidef_conjTranspose_mul_self A
  have v := Matrix.posSemidef_conjTranspose_mul_self V
  rw [pin_gauge_right hu ht V,pin_gauge_right hu ht A, ← gauge_scale hc (p v) hu,
    ← Matrix.smul_mul,← Matrix.mul_smul,← kronecker_smul]
  exact ⟨fun pos => positive_mono pos hu (p (v.smul hc)) (p a) (h (hp pos)),
    fun neg => negative_mono neg (p a) (p (v.smul hc)) (h (hn neg))⟩


end PinnedRates
#print axioms PinnedRates.pin_gauge_gram
#print axioms PinnedRates.pin_gauge_right
#print axioms PinnedRates.pin_amp_order
#print axioms PinnedRates.pin_signed_gram