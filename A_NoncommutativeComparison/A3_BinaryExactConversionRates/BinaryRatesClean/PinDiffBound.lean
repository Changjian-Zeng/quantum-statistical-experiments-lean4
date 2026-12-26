import PinDiffRecovery

noncomputable section
namespace PinnedRates
open Matrix QuantumCommon QCert BlockDiagMemory RegularBridge WindowBridge WordFixed AnchorLift
open AnchorRates Real Filter
open JointGrid (OpenPowers Packet Full blockChart)
open scoped MatrixOrder ComplexOrder Kronecker NNReal
set_option maxHeartbeats 2000000

variable {L : Type} {w : L → ℝ} {X Y : Packet (Option L)}
    {n : ℕ} {s r t : ℝ}

theorem diff_state (X : Packet (Option L)) (h : (X.val none).trace.re = 1) :
    IsQuantumState (X.val none) := by
  refine ⟨(X.hp none).posSemidef,Complex.ext h ?_⟩
  exact (Complex.nonneg_iff.mp (X.hp none).posSemidef.trace_nonneg).2.symm

theorem diff_arith {K C a b δ η z : ℝ}
    (k : 0 ≤ K) (c : 0 ≤ C) (hn : 0 < n) (hz : z ≤ η) (hd : δ ≤ η)
    (h : log 2 ≤ η*n)
    (p : (n:ℝ) * a ≤ (n:ℝ) * b + log 2 + z * (n*K) + z * (C*n) + (δ*n+η*n)) :
    a ≤ b + η*(K+C+3) := by
  have nn := Nat.cast_nonneg (α:=ℝ) n
  apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr hn : 0 < (n:ℝ))
  linarith only [p,h,mul_le_mul_of_nonneg_right hz (mul_nonneg nn k),
    mul_le_mul_of_nonneg_right hz (mul_nonneg c nn),mul_le_mul_of_nonneg_right hd nn]

namespace PinDifferential
variable {hw : OpenPowers w} (d : PinDifferential hw)

theorem weak_bound [Finite L] (hx : (X.val none).trace.re = 1)
    (hy : (Y.val none).trace.re = 1) (weak : WeakPowers w X Y)
    (recover : DiffRecovery w Y) :
    d.read X ≤ d.read Y := by
  obtain ⟨K,k,g⟩ := diff_remainder hw Y
  obtain ⟨C,c,f⟩ := recover
  by_contra! bad
  have h : 0 < (d.read X - d.read Y) / (K+C+3) := div_pos (sub_pos.mpr bad) (by positivity)
  obtain ⟨η,hη,e⟩ := exists_between (lt_min h zero_lt_one)
  obtain ⟨lt,one⟩ := lt_min_iff.mp e
  obtain ⟨ε,pe,hε⟩ := f η hη one
  let δ := min η ε
  obtain ⟨N,l⟩ := exists_nat_gt (log 2 / η)
  obtain ⟨n,hn,hn',p,Γ,m,u⟩ := ((eventually_gt_atTop 0).and ((eventually_ge_atTop N).and
    (hε.and (weak δ (lt_min hη pe))))).exists
  let σ := Γ.apply (tensorPowerMat (X.val none) n)
  have x := tensorPowerMat_isQuantumState (diff_state X hx) n
  have y := tensorPowerMat_isQuantumState (diff_state Y hy) n
  have hs : IsQuantumState σ := ⟨Γ.apply_posSemidef x.1,(Γ.apply_trace _).trans x.2⟩
  have le : σ ≤ exp (ε*n) • tensorPowerMat (Y.val none) n :=
    m.trans (smul_le_smul_of_nonneg_right
      (exp_le_exp.mpr (mul_le_mul_of_nonneg_right (min_le_right _ _) (Nat.cast_nonneg _)))
      y.1.nonneg)
  obtain ⟨z,hz,zle,P,Q,a,b,eq,Φ,v,j⟩ := p σ hs le
  have tr := diff_trace hs y.2 eq Φ v
  have zz : z ≤ 1 := NNReal.coe_le_coe.mp (zle.trans one.le)
  have rg := g n hn z hz zz Q b tr
  have zc := d.read_residual (Y := Y.tensor n) y.2 a b eq hz rg
  have xc := d.read_output (X := X.tensor n) (Y := Y.tensor n) (t:=δ*n+η*n)
    x.2 a hz (C*n) (Φ.comp Γ) ((CPTPMap.comp_apply Φ Γ (tensorPowerMat (X.val none) n)).trans v)
    (fun i => (u i).trans (j i))
  rw [d.read_tensor hy] at zc
  rw [d.read_tensor hx] at xc
  have l2 := (div_lt_iff₀ hη).mp (l.trans_le (Nat.cast_le.mpr hn'))
  rw [mul_comm] at l2
  have low := diff_arith (a:=d.read X) (b:=d.read Y) k c hn zle
    (min_le_left η ε) l2.le (by linarith only [zc,xc])
  have high := (lt_div_iff₀ (by positivity : 0 < K+C+3)).mp lt
  linarith only [low,high]

end PinDifferential

end PinnedRates
#print axioms PinnedRates.diff_state
#print axioms PinnedRates.diff_arith
#print axioms PinnedRates.PinDifferential.weak_bound