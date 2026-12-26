import PinRevBranch
import PinnedSystem
import OrdinaryLaw

noncomputable section
namespace PinRev
open Matrix QuantumCommon QCert BlockDiagMemory Real RegularBridge WindowBridge
open JointGrid JointLift SingleSign CongruentForms
open scoped MatrixOrder ComplexOrder Kronecker NNReal
set_option maxHeartbeats 1500000
variable {L D : Type} [Fintype D] [DecidableEq D] {w : L → ℝ}

open PinnedRates (Pins scale shiftPacket)

structure Reverse (w : L → ℝ) (f : Packet (Option L) → ℝ) : Prop where
  nn : ∀ X, 0 ≤ f X
  sum : ∀ X Y, f (X.sum Y) = f X + f Y
  prod : ∀ X Y, f (X.prod Y) = f X * f Y
  one : f (Packet.one (Option L)) = 1
  scalar : ∀ {c : ℝ≥0} (hc : 0 < c) X, f (scale w hc X) = (c:ℝ) * f X
  mono : ∀ {X Y}, Pins w X Y → f Y ≤ f X

theorem reverse_char (hw : OpenPowers w) :
    let _ := PinnedRates.packetRing hw
    let _ := PinnedRates.packetAlgebra hw
    ∀ σ : PinnedRates.Space w →+* ℝ, (∀ a, 0 ≤ σ a) →
      (∀ (c : ℝ≥0) a, σ (c • a) = (c:ℝ) * σ a) →
      (∀ a b, PinnedRates.Below w a b → σ b ≤ σ a) →
      Reverse w (fun X => σ (PinnedRates.tag w X)) := by
  intro inst alg σ hn hs hm
  refine ⟨fun X => hn _,fun X Y => map_add σ (PinnedRates.tag w X) (PinnedRates.tag w Y),
    fun X Y => map_mul σ (PinnedRates.tag w X) (PinnedRates.tag w Y),map_one σ,?_,
    fun h => hm _ _ (PinnedRates.below_tag.mpr h)⟩
  intro c hc X
  rw [← PinnedRates.smul_tag hw hc,hs]

variable {f : Packet (Option L) → ℝ}

theorem shift_pos (hw : OpenPowers w) (r : Reverse w f) (a : ℝ) :
    0 < f (shiftPacket w a) := by
  have q := (PinnedRates.shift_add hw a (-a)).2
  rw [add_neg_cancel] at q
  have p := r.mono (q.trans (PinnedRates.shift_zero hw).1)
  rw [r.one,r.prod] at p
  exact pos_of_mul_pos_left (zero_lt_one.trans_le p) (r.nn _)

theorem eval_pos [Finite L] (hw : OpenPowers w) (r : Reverse w f)
    (X : Packet (Option L)) [Nonempty X.D] : 0 < f X := by
  have hp := (Complex.pos_iff.mp (X.hp none).trace_pos).1
  let c : ℝ≥0 := ⟨(X.val none).trace.re⁻¹,(inv_pos.mpr hp).le⟩
  have hc : 0 < c := NNReal.coe_pos.mp (inv_pos.mpr hp)
  have he : ((scale w hc X).val none).trace.re = 1 := by
    change ((c:ℝ) • X.val none).trace.re = 1
    rw [Matrix.trace_smul,Complex.real_smul,Complex.re_ofReal_mul]
    exact inv_mul_cancel₀ hp.ne'
  obtain ⟨_,b,_,q⟩ := PinnedRates.pinned_box_re hw _ he
  have h := (shift_pos hw r b).trans_le (r.mono q)
  rw [r.scalar hc] at h
  exact pos_of_mul_pos_right h (NNReal.coe_nonneg c)

theorem eval_unitary (hw : OpenPowers w) (r : Reverse w f)
    (X Y : Packet (Option L)) (U : Matrix Y.D X.D ℂ) (hu : Uᴴ*U = 1)
    (hv : U*Uᴴ = 1) (e : ∀ i, U * X.val i = Y.val i * U) : f X = f Y := by
  have p (A B : Packet (Option L)) (V : Matrix B.D A.D ℂ) (ha : Vᴴ * V = 1)
      (hb : V * Vᴴ = 1) (g : ∀ i, V * A.val i = B.val i * V) : Pins w A B := by
    let K := fun _ : Unit => V
    have hk : ∑ j, (K j)ᴴ * K j = 1 := by simp [K,ha]
    refine ⟨kraus_channel K hk,?_,?_⟩
    · rw [kraus_channel_apply,Fintype.sum_unique]
      change V * A.val none * Vᴴ = _
      rw [g,Matrix.mul_assoc,hb,Matrix.mul_one]
    intro i I fi di T ht
    let W := (1:Sq I) ⊗ₖ V
    let P := (1:Sq I) ⊗ₖ A.val (some i)
    let Q := (1:Sq I) ⊗ₖ B.val (some i)
    have hw' : Wᴴ * W = 1 := by
      simp only [W,conjTranspose_kronecker,conjTranspose_one,← mul_kronecker_mul,
        Matrix.one_mul,ha,one_kronecker_one]
    have u : Q * W = W * P := by
      simp only [P,Q,W,← mul_kronecker_mul,Matrix.one_mul,g]
    have k : (amp I (kraus_channel K hk)).apply T = W * T * Wᴴ := by
      ext ⟨a,x⟩ ⟨b,y⟩ : 1
      rw [amp_apply,kraus_channel_apply]
      have t := congrArg (fun M => M x y) (amp_isometry_block V T a b)
      simpa only [K,W,Fintype.sum_unique,Matrix.submatrix_apply] using t.symm
    have c : Q * (W * T * Wᴴ) * Qᴴ = W * (P * T * Pᴴ) * Wᴴ := by
      have q := congrArg Matrix.conjTranspose u
      rw [conjTranspose_mul,conjTranspose_mul] at q
      rw [← Matrix.mul_assoc,← Matrix.mul_assoc,u]
      simp only [Matrix.mul_assoc,q]
    rw [mul_zero,exp_zero,one_mul,k,c,gauge_iso hw' (ht.mul_mul_conjTranspose_same P) (hw i).2.1]
    exact ⟨fun _ => le_rfl,fun _ => le_rfl⟩
  have d (i) : Uᴴ * Y.val i = X.val i * Uᴴ := by
    have a := congrArg (fun M => Uᴴ * M * Uᴴ) (e i)
    simp only [← Matrix.mul_assoc,hu,Matrix.one_mul] at a
    rw [Matrix.mul_assoc _ U Uᴴ,hv,Matrix.mul_one] at a
    exact a.symm
  exact le_antisymm (r.mono (p Y X Uᴴ (by rwa [conjTranspose_conjTranspose])
    (by rwa [conjTranspose_conjTranspose]) d)) (r.mono (p X Y U hu hv e))

end PinRev
#print axioms PinRev.Reverse
#print axioms PinRev.reverse_char
#print axioms PinRev.shift_pos
#print axioms PinRev.eval_pos
#print axioms PinRev.eval_unitary