import OrderReflect
import PinRevOrder

noncomputable section
namespace OrderFamily
open Matrix QuantumCommon QCert BlockDiagMemory Real Filter Topology
open JointGrid SingleSign CongruentForms RegularBridge PinRev
open scoped MatrixOrder ComplexOrder Kronecker
set_option maxHeartbeats 1700000

variable {L D : Type} [Fintype D] [DecidableEq D] [Fintype L]
    {f : Packet L → ℝ} {c : L → ℝ} {X Y : L → Sq D}

theorem MaxBound.contract (r : MaxBound c f)
    (hx : ∀ i, (X i).PosDef) (hy : ∀ i, (Y i).PosDef)
    (K : Sq D) (hk : Kᴴ * K ≤ 1) (e : ∀ i, K * X i * Kᴴ = Y i) :
    f (packetOf Y hy) ≤ f (packetOf X hx) := by
  have a : Tendsto (fun t : ℝ => t ^ (∑ i, c i)) (𝓝[<] 1) (𝓝 1) := by
    simpa using ((show Tendsto (fun t : ℝ => t) (𝓝 1) (𝓝 1) from tendsto_id).mono_left
      (nhdsWithin_le_nhds (s := Set.Iio (1:ℝ)))).rpow_const
      (p := ∑ i, c i) (Or.inl one_ne_zero)
  have z := a.mul_const (f (packetOf Y hy))
  rw [one_mul] at z
  apply le_of_tendsto z
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (lt_mem_nhds one_pos)]
    with t ht hp
  change t < 1 at ht
  change 0 < t at hp
  obtain ⟨W,hw,d⟩ := residual hk hp ht
  let Z := fun i => W * X i * Wᴴ
  have hz : ∀ i, (Z i).PosDef := by
    intro i
    unfold Z
    rw [hw.isHermitian.eq]
    exact surround hw (hx i)
  let V := packetOf (fun i => t • Y i) (fun i => (hy i).smul hp)
  have h : Exact X (V.sum (packetOf Z hz)).val := by
    refine ⟨contractChannel _ _ d,fun i => ?_⟩
    change (contractChannel _ _ d).apply (X i) = fromBlocks (t • Y i) 0 0 (W * X i * Wᴴ)
    rw [contract_apply,conjTranspose_smul,star_trivial,Matrix.smul_mul,Matrix.smul_mul,
      Matrix.mul_smul,smul_smul,← exp_add,add_halves,exp_log hp,e i]
  rw [← r.uniform (.inr r.mono) hy hp]
  exact (r.below V (packetOf Z hz)).trans (r.mono (packetOf X hx) _ h)

variable [DecidableEq L] {b : L}

theorem reflected_step {A B : Sq D} (ha : A.PosDef) (hb : B.PosDef) (Q : Sq D) :
    reverseOp A B * reflection B Q * (reverseOp A B)ᴴ = reflection A Q := by
  have l : reverseOp A B * CFC.sqrt B = CFC.sqrt A := by
    rw [reverseOp,Matrix.mul_assoc,mul_eq_one_comm.mp (form_root_mul_inv hb),Matrix.mul_one]
  have d : CFC.sqrt B * (reverseOp A B)ᴴ = CFC.sqrt A := by
    simpa only [conjTranspose_mul,(form_sqrt_pos ha).isHermitian.eq,form_root_self] using
      congrArg Matrix.conjTranspose l
  unfold reflection
  rw [← Matrix.mul_assoc,← Matrix.mul_assoc,l,Matrix.mul_assoc _ (CFC.sqrt B),d]

theorem MaxBound.mirror_order (r : MaxBound c f) (hb : 0 < c b)
    (hx : ∀ i, (X i).PosDef) (hy : ∀ i, (Y i).PosDef) (le : ∀ i, X i ≤ Y i) :
    f (mirror b (packetOf X hx)) ≤ f (mirror b (packetOf Y hy)) := by
  let Z : L → Sq D := fun i => if i = b then X b else Y i
  have hz : ∀ i, (Z i).PosDef := by
    intro i
    unfold Z
    split
    · exact hx b
    exact hy i
  have hzb : Z b = X b := by simp [Z]
  have u : f (mirror b (packetOf Z hz)) ≤ f (mirror b (packetOf Y hy)) := by
    obtain ⟨hk,d⟩ := reverse_op (hx b) (hy b) (le b)
    apply r.contract (mirror_pos b hy) (mirror_pos b hz) _ hk
    intro i
    by_cases hi : i = b
    · simpa only [hi,mirrorAt,ite_true,hzb] using d
    simp only [mirrorAt,ite_eq_right hi,hzb,Z]
    exact reflected_step (hx b) (hy b) (Y i)
  apply le_trans _ u
  refine r.background hb (mirror_pos b hz) (mirror_pos b hx) (by simp [mirrorAt,hzb]) ?_
  intro i hi
  simp only [mirrorAt,ite_eq_right hi,hzb,Z,reflection]
  have p := (Matrix.le_iff.mp (form_inv_le (hx i) (hy i) (le i))).conjTranspose_mul_mul_same
    (CFC.sqrt (X b))
  rwa [form_root_self,Matrix.mul_sub,Matrix.sub_mul,← Matrix.le_iff] at p

theorem Upper.ordinary (r : Upper c f) (hb : 0 < c b) (hs : ∑ i, c i = 1)
    (hn : ∀ i, i ≠ b → c i ≤ 0) :
    Ordinary (mirrorCoeff b c) (fun X => f (mirror b X)) := by
  refine ⟨?_,by rw [mirror_degree]; exact hb,?_,?_,?_,?_,?_,?_⟩
  · intro i
    unfold mirrorCoeff
    split
    · rw [hs]
      exact zero_le_one
    next h => exact neg_nonneg.mpr (hn i h)
  · exact fun X hx => r.pos _ hx
  · intro X Y
    rw [mirror_sum,r.add]
  · intro X Y
    rw [mirror_prod,r.mul]
  · intro x
    rw [mirror_scalar,r.scalar,mirror_weight]
  · intro X Y U hu hv e
    exact unitary_value (.inr r.mono) _ _ U hu hv (mirror_unitary b X.hp Y.hp U hu hv e)
  · exact fun hx hy le => r.bound.mirror_order hb hx hy le

end OrderFamily
