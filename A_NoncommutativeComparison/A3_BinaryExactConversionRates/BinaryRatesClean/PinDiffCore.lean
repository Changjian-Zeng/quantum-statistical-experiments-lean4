import PinDiffScaled

noncomputable section
namespace PinnedRates
open Matrix QuantumCommon QCert BlockDiagMemory RegularBridge WindowBridge WordFixed AnchorLift
open AnchorRates Real Filter
open JointGrid (OpenPowers Packet Full blockChart)
open scoped MatrixOrder ComplexOrder Kronecker NNReal
set_option maxHeartbeats 2000000

variable {L : Type} {w : L → ℝ} {X Y : Packet (Option L)}
    {n : ℕ} {s r t : ℝ}


open JointLift JointGrid
variable {I O E : Type} [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O]
    [Fintype E] {A B a b : ℝ} {T H : Sq I} {K : E → Matrix O I ℂ}

theorem diff_id_le {a b : ℝ} (h : a ≤ b) :
    a • (1:Sq I) ≤ b • (1:Sq I) :=
  smul_le_smul_of_nonneg_right h Matrix.PosSemidef.one.nonneg

theorem diff_one_le (ht : 0 ≤ t) : (1:Sq I) ≤ exp t • (1:Sq I) := by
  simpa only [one_smul] using diff_id_le (I:=I) (one_le_exp_iff.mpr ht)

theorem DiffBand.scaled (g : DiffBand Y) : DiffBandScaled Y := by
  intro η δ a b
  obtain ⟨ε,e,f⟩ := g η δ a b
  refine ⟨ε,e,?_⟩
  filter_upwards [f] with n h
  intro σ hs le
  obtain ⟨E,fE,K,k,u,r,c,q⟩ := h σ hs le
  have p : (1:Sq (Fin n → Y.D)) ≤ exp (δ*n) • (1:Sq (Fin n → Y.D)) :=
    diff_one_le (mul_nonneg b.le (Nat.cast_nonneg n))
  refine ⟨E,fE,K,1,?_⟩
  simp only [Matrix.one_mul,Matrix.mul_one]
  exact ⟨k,u,c,r,c.trans p,fun i => ⟨q i,1,by simp,by simpa using p,by simpa using p⟩⟩

theorem DiffBandScaled.core (g : DiffBandScaled Y) : DiffCore Y := by
  intro η δ a b
  obtain ⟨ε,e,f⟩ := g η (δ/6) a (by positivity)
  refine ⟨ε,e,?_⟩
  filter_upwards [f] with n h
  intro σ hs le
  obtain ⟨E,_,G,F,k,u,c,r,l,q⟩ := h σ hs le
  refine ⟨E,_,fun j => F * G j * F,k,u,c,fun i => ?_⟩
  obtain ⟨p,U,eq,ur,uc⟩ := q i
  let H := tensorPowerMat (Y.val (some i)) n
  let V := fun j => H * G j * H⁻¹
  have pt : H.PosDef := tensorPowerMat_posDef (Y.hp _) n
  have it : H⁻¹ * H = 1 :=
    Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp pt.isUnit)
  have v (j : E) : V j * H = H * G j := by
    rw [show V j = _ from rfl,Matrix.mul_assoc _ H⁻¹ H,it,Matrix.mul_one]
  have z := p.both r l v
  have e1 := diff_scale_row z.1 ur
  have e2 := diff_scale_col z.2 uc
  rw [show 6*(δ/6*n) = δ*n by ring] at e1 e2
  refine ⟨fun j => U * V j * U,?_,e1,e2⟩
  intro j
  change U * V j * U * H = H * (F * G j * F)
  change U * H = H * F at eq
  rw [Matrix.mul_assoc _ U H,eq,← Matrix.mul_assoc,Matrix.mul_assoc U (V j) H,v,
    ← Matrix.mul_assoc U H,eq]
  simp only [Matrix.mul_assoc]

end PinnedRates
#print axioms PinnedRates.diff_id_le
#print axioms PinnedRates.diff_one_le
#print axioms PinnedRates.DiffBand.scaled
#print axioms PinnedRates.DiffBandScaled.core