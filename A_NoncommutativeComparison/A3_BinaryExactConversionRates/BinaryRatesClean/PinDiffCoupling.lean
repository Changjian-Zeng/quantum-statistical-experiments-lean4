import PinDiffRestore

noncomputable section
namespace PinnedRates
open Matrix QuantumCommon QCert BlockDiagMemory RegularBridge WindowBridge WordFixed AnchorLift
open AnchorRates Real Filter
open JointGrid (OpenPowers Packet Full blockChart)
open scoped MatrixOrder ComplexOrder Kronecker NNReal
set_option maxHeartbeats 650000

variable {L : Type} {w : L → ℝ} {X Y : Packet (Option L)}
    {n : ℕ} {s r t : ℝ}


open JointLift JointGrid
variable {I O E : Type} [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O]
    [Fintype E] {A B a b : ℝ} {T H : Sq I} {K : E → Matrix O I ℂ}

open scoped Matrix.Norms.L2Operator Topology
open PeakForms

theorem diff_near [Nonempty I] (f : ℝ → Sq I) (c : Continuous f) (e : f 0 = 1)
    (p : ∀ x, (f x).PosSemidef) (h : 0 < t) :
    ∀ᶠ s : ℝ in 𝓝 0, f s ≤ exp t • (1:Sq I) := by
  have g : Continuous (fun x => ‖f x‖) := c.norm
  have q : ‖f 0‖ < exp t := by
    rw [e,norm_one]
    exact one_lt_exp_iff.mpr h
  filter_upwards [g.continuousAt.eventually (gt_mem_nhds q)] with s hs
  have y : ‖exp (-t) • f s‖ ≤ 1 := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (exp_pos _),exp_neg,
      inv_mul_le_iff₀ (exp_pos _),mul_one]
    exact le_of_lt hs
  have b := (CStarAlgebra.norm_le_one_iff_of_nonneg _
    ((p s).smul (exp_pos (-t)).le).nonneg).mp y
  have u := smul_le_smul_of_nonneg_left b (exp_pos t).le
  rwa [smul_smul,← exp_add,add_neg_cancel,exp_zero,one_smul] at u

theorem diff_coupling [Nonempty I] (p : T.PosDef) (q : H.PosDef) (a : ℝ) (h : 0 < t) :
    ∀ᶠ s : ℝ in 𝓝 0, DiffCoupling H (exp (a*s) • massPower T s) t := by
  let W := fun s => exp (a*s) • massPower T s
  let F := fun s => H * W s * H⁻¹
  have eq : H⁻¹ * H = 1 := Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp q.isUnit)
  obtain ⟨P,m,v,b,e⟩ := mass_spectrum p
  have f (s : ℝ) : massPower T s = binEval P (fun i => m i ^ s) := by rw [← e,mass_power v b]
  have hc : Continuous (fun s => massPower T s) := by
    simp only [f,binEval]
    refine continuous_finsetSum _ fun i _ => ?_
    simp only [rpow_def_of_pos (b i)]
    fun_prop
  have c : Continuous F := by
    unfold F W
    fun_prop
  have z : F 0 = 1 := by
    have a : massPower T 0 = 1 := by simpa [f,binEval] using v.total
    simpa only [F,W,a,mul_zero,exp_zero,one_smul,Matrix.mul_one] using mul_eq_one_comm.mp eq
  have u := diff_near (fun s => F s * (F s)ᴴ) (by fun_prop) (by simp [z])
    (fun _ => Matrix.posSemidef_self_mul_conjTranspose _) h
  have l := diff_near (fun s => (F s)ᴴ * F s) (by fun_prop) (by simp [z])
    (fun _ => Matrix.posSemidef_conjTranspose_mul_self _) h
  filter_upwards [u,l] with s hs gs
  refine ⟨F s,?_,hs,gs⟩
  simp only [F,W,Matrix.mul_assoc _ H⁻¹ H,eq,Matrix.mul_one]

theorem DiffCoupling.tensor (g : DiffCoupling H T t) (n : ℕ) :
    DiffCoupling (tensorPowerMat H n) (tensorPowerMat T n) (t*n) := by
  obtain ⟨U,eq,u,l⟩ := g
  refine ⟨tensorPowerMat U n,by rw [tensorPowerMat_mul,tensorPowerMat_mul,eq],?_,?_⟩
  · rw [tensorPowerMat_conjTranspose,tensorPowerMat_mul]
    exact diff_tensor_upper (Matrix.posSemidef_self_mul_conjTranspose _) u n
  · rw [tensorPowerMat_conjTranspose,tensorPowerMat_mul]
    exact diff_tensor_upper (Matrix.posSemidef_conjTranspose_mul_self _) l n

theorem diff_couplings [Finite L] [Nonempty Y.D] (a : ℝ) (h : 0 < t) :
    ∃ s₀ : ℝ, 0 < s₀ ∧ ∀ s : ℝ, 0 < s → s < s₀ → ∀ n : ℕ, ∀ i,
      DiffCoupling (tensorPowerMat (Y.val (some i)) n)
        (exp (a*n*s) • massPower (tensorPowerMat (Y.val none) n) s) (t*n) := by
  have f (i : L) := diff_coupling (Y.hp none) (Y.hp (some i)) a h
  obtain ⟨d,p,q⟩ := Metric.eventually_nhds_iff.mp (eventually_all.mpr f)
  refine ⟨d,p,fun s hp hs n i => ?_⟩
  have r := (q (y:=s) (by rwa [Real.dist_eq,sub_zero,abs_of_pos hp]) i).tensor n
  rw [diff_tensor_scale,← exp_nat_mul,show (n:ℝ)*(a*s)=a*n*s by ring] at r
  rw [mass_tensor (Y.hp _) s]
  exact r

end PinnedRates
#print axioms PinnedRates.diff_near
#print axioms PinnedRates.diff_coupling
#print axioms PinnedRates.DiffCoupling.tensor
#print axioms PinnedRates.diff_couplings