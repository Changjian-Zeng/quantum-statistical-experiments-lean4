import OrderWeighted
import PetzColumn
import KrausInverse
import PinRevEqualPower

noncomputable section
namespace OrderFamily
open Matrix QuantumCommon QCert BlockDiagMemory Real
open JointGrid CongruentForms PeakForms SlopeForms CircleRead ArcOrder WordFixed
open TargetForms ArcFamily ExteriorPowers
open scoped MatrixOrder ComplexOrder Kronecker
set_option maxHeartbeats 460000

variable {L : Type} [Fintype L] [DecidableEq L] {c : L → ℝ}

omit [Fintype L] in
theorem reverse_each (b : L) (X Y : Packet L)
    {E : Type} [Fintype E] (K : E → Matrix Y.D X.D ℂ)
    (gram : ∑ k, (K k)ᴴ * K k = 1) (out : ∀ i, ∑ k, K k * X.val i * (K k)ᴴ = Y.val i) :
    ∃ V : E → Matrix (mirror b X).D (mirror b Y).D ℂ,
      (∑ k, (V k)ᴴ * V k = 1) ∧
      ∀ i k, V k * (mirror b Y).val i * (V k)ᴴ ≤ (mirror b X).val i := by
  refine ⟨reverseKraus (X.val b) (Y.val b) K,
    reverse_gram (X.hp b) (Y.hp b) K (out b),fun i k => ?_⟩
  let V := reverseKraus (X.val b) (Y.val b) K k
  change V * mirrorAt b Y.val i * Vᴴ ≤ mirrorAt b X.val i
  by_cases hi : i = b
  · rw [hi,mirrorAt,mirrorAt,ite_eq_left rfl,ite_eq_left rfl]
    exact reverse_base (X.hp b) (Y.hp b) K gram k
  have push : K k * X.val i * (K k)ᴴ ≤ Y.val i := by
    rw [← out i]
    exact Finset.single_le_sum (f := fun j => K j * X.val i * (K j)ᴴ)
      (fun j _ => ((X.hp i).posSemidef.mul_mul_conjTranspose_same _).nonneg) (Finset.mem_univ k)
  simp only [mirrorAt,ite_eq_right hi]
  exact reverse_row (X.hp b) (Y.hp b) K k (ArcOrder.kraus_inverse (X.hp i) (Y.hp i) push)

theorem elevated_dpi (b : L) (s : ArcFamily.Partition c)
    (hd : 0 < ∑ i, c i) (hb : c b = 1)
    {X Y : Packet L} [Nonempty X.D] [Nonempty Y.D] (h : Exact X.val Y.val) :
    elevated b s Y ≤ elevated b s X := by
  have pos : ∀ X : Packet L, Nonempty X.D → 0 < elevated b s X :=
    fun X e => (trace_law hd (operator_compatible s)).pos (mirror b X) e
  have q := div_pos hd (mul_pos _root_.two_pos s.index.ht)
  apply power_loss (pos Y inferInstance) (pos X inferInstance) q
    (Fintype.card Y.D ^ 2) (Fintype.card X.D ^ 2 + Fintype.card Y.D ^ 2)
  intro n
  obtain ⟨E, _, K, card, norm, out⟩ := compress_map h n
  obtain ⟨V,gram,push⟩ := reverse_each b (compress X n) (compress Y n) K norm out
  have t := packet_compare s.label (mirror b (compress Y n)) (mirror b (compress X n)) V gram push q
  have w := mul_le_mul_of_nonneg_right (loss_mono q (card_pairClass Y.D n) card)
    (pow_nonneg (pos X inferInstance).le n)
  rw [← elevated_compress b s hd hb Y n, ← elevated_compress b s hd hb X n,
    elevated_trace,elevated_trace]
  rw [← elevated_compress b s hd hb X n,elevated_trace] at w
  exact t.trans w

theorem elevated_mul (b : L) (s : ArcFamily.Partition c) (X Y : Packet L) :
    elevated b s (X.prod Y) = elevated b s X * elevated b s Y := by
  have p := (operator_compatible s).pos
  have h := (PinRev.mass_angle (p (mirror b X)) (-(∑ i, c i))).2
  rw [neg_neg] at h
  unfold elevated traceValue
  rw [mirror_prod,compatible_product (operator_compatible s)]
  change (RegularBridge.massPower (operator s (mirror b X) ⊗ₖ operator s (mirror b Y))
    (∑ i, c i)).trace.re = _
  rw [PinRev.mass_product (p (mirror b X)) (p (mirror b Y)),
    trace_kronecker,Complex.mul_re,(Complex.nonneg_iff.mp h.posSemidef.trace_nonneg).2.symm,
    zero_mul,sub_zero]

theorem elevated_unit (b : L) (s : ArcFamily.Partition c) (hd : 0 < ∑ i, c i) :
    elevated b s (Packet.one L) = 1 := by
  let X := Packet.one L
  have a := trace_law hd (operator_compatible s)
  have h : 0 < elevated b s X := a.pos _ (inferInstanceAs (Nonempty Unit))
  have e : elevated b s (X.prod X) = elevated b s X := by
    let u := Equiv.punitProd Unit
    rw [elevated,mirror_prod,elevated]
    have hi : ((permute u)ᴴ)ᴴ * (permute u)ᴴ = 1 := by
      rw [conjTranspose_conjTranspose,permute_coiso]
    have hj : (permute u)ᴴ * ((permute u)ᴴ)ᴴ = 1 := by
      rw [conjTranspose_conjTranspose,permute_iso]
    refine a.unitary _ _ (permute u)ᴴ hi hj (fun i => ?_)
    let M : Sq Unit := mirrorAt b X.val i
    have row : M = 1 := by
      change (if i = b then (1:Sq Unit) else reflection (1:Sq Unit) (1:Sq Unit)) = 1
      rw [reflection,show (1:Sq Unit)⁻¹ = 1 from Matrix.inv_eq_right_inv (Matrix.mul_one _),Matrix.mul_one,CFC.sqrt_mul_sqrt_self _ Matrix.PosSemidef.one.nonneg]
      simp
    change (permute u)ᴴ * (M ⊗ₖ M) = M * (permute u)ᴴ
    rw [row,one_kronecker_one,Matrix.one_mul,Matrix.mul_one]
  rw [elevated_mul] at e
  exact mul_left_cancel₀ h.ne' (e.trans (mul_one _).symm)

theorem elevated_scalar (b : L) (s : ArcFamily.Partition c) (hd : 0 < ∑ i, c i) (x : L → ℝ) :
    elevated b s (scalarInput x) = exp (∑ i, x i * mirrorCoeff b c i) := by
  have e := operator_link s hd (mirror b (scalarInput x)) (mirror b (Packet.one L))
    (1 : Sq Unit) (mirrorLog b x)
    (mirror_link b (scalarInput x) (Packet.one L) (1 : Sq Unit) x (fun i => by
      change (exp (x i) • (1:Sq Unit)) * 1 = exp (x i) • ((1:Sq Unit) * 1)
      rw [Matrix.mul_one,Matrix.mul_one]))
  have u := elevated_unit b s hd
  have a := mass_weighted ((operator_compatible s).pos (mirror b (scalarInput x)))
    ((operator_compatible s).pos (mirror b (Packet.one L)))
    (R := (1 : Sq Unit)) (z := (∑ i, mirrorLog b x i * c i)/(∑ i, c i))
    (q := ∑ i, c i) (exp_pos (∑ i, x i * mirrorCoeff b c i))
    (by rw [log_exp,div_mul_cancel₀ _ hd.ne',mirror_weight]) e
  rw [Matrix.mul_one,Matrix.one_mul] at a
  unfold elevated traceValue at u ⊢
  have t := congrArg (fun M : Sq Unit => M.trace.re) a
  rw [trace_smul,Complex.real_smul,Complex.re_ofReal_mul] at t
  exact t.trans ((congrArg (fun z : ℝ => exp (∑ i, x i * mirrorCoeff b c i) * z) u).trans
    (mul_one _))

end OrderFamily
