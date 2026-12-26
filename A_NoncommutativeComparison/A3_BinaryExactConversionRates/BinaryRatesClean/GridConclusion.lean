import DirectGrid
import WordTest

noncomputable section
namespace WordFixed
open Matrix QuantumCommon QCert BlockDiagMemory Real ConsumerResolvent WindowBridge
open RegularBridge (GridEstimate SignedNode)
open scoped MatrixOrder ComplexOrder
set_option maxHeartbeats 4000000

variable {I G : Type} [Fintype I] [DecidableEq I] [Fintype G] [DecidableEq G]
    {Z : Fin 2 → Sq I} {Y : Fin 2 → Sq G} {a b : ℕ} {r : ℝ}

theorem HasMeet.power (hm : HasMeet Z) (n : ℕ) : HasMeet (fcBlock Z n) := by
  obtain ⟨u⟩ := charts_exist Z
  have ne := u.nonempty hm
  let A := rect u.H n
  have h : Aᴴ*A = 1 := rect_isometry u.hi n
  have he : A*Aᴴ = tensorPowerMat (u.H*u.Hᴴ) n := by
    unfold A
    rw [rect_star,rect_mul]
    rfl
  have p := u.tensor_meet n
  rw [← he] at p
  obtain ⟨x,nx⟩ := exists_ne (0 : (Fin n → u.F) → ℂ)
  have k : Aᴴ *ᵥ (A *ᵥ x) = x := by rw [Matrix.mulVec_mulVec,h,Matrix.one_mulVec]
  refine ⟨A *ᵥ x,fun e => nx (by rw [e,Matrix.mulVec_zero] at k; exact k.symm),?_,?_⟩
  · have e := congrArg (fun T => T *ᵥ (A *ᵥ x)) p.2.2.1
    simpa only [← Matrix.mulVec_mulVec,k] using e
  · have e := congrArg (fun T => T *ᵥ (A *ᵥ x)) p.2.2.2.1
    simpa only [← Matrix.mulVec_mulVec,k] using e

theorem Charts.root_tensor (u : Charts Z) (hz : ∀ i, IsQuantumState (Z i))
    (n : ℕ) (i : Fin 2) (s : ℝ) :
    u.root n i s = tensorPowerMat (CFC.sqrt (u.form i s)) n := by
  have e : (rect u.H n)ᴴ * atAnglePower (fcBlock Z n i) (-2*s) * rect u.H n =
      tensorPowerMat (u.form i s) n := by
    unfold fcBlock
    rw [atAngle_power_tensor (hz i).1, u.form_restore hz i s, rect_star]
    change rect u.Hᴴ n * rect _ n * rect u.H n = _
    rw [rect_mul,rect_mul]
    rfl
  have p := tensorPowerMat_posSemidef (CFC.sqrt_nonneg (u.form i s)).posSemidef n
  have r := CFC.sqrt_sq _ p.nonneg
  rw [sq,tensorPowerMat_mul,CFC.sqrt_mul_sqrt_self _ (u.form_pos hz i s)] at r
  rw [Charts.root,e,r]

/-- A common map on the original intersection, independent of the row and of the
    signed mesh point. The factor 4 cancels the normalization in GridEstimate. -/
def GridSupply (u : Charts Z) (v : Charts Y) (k₀ : ℕ) : Prop :=
  ∀ k : ℕ, k₀ ≤ k → 2 ≤ k → ∀ η : ℝ, 0 < η → ∀ M : ℕ, 0 < M →
    ∃ N : ℕ, M ≤ N ∧ ∃ Γ : CPTPMap (Fin N → u.F) (Fin N → v.F),
      ∀ i s, SignedNode (1/k) s →
        GridEstimate Γ (tensorPowerMat (CFC.sqrt (u.form i s)) N)
          (tensorPowerMat (CFC.sqrt (v.form i s)) N) N (4*η) s

theorem rate_from_grid [Nonempty G] (hz : ∀ i, IsQuantumState (Z i))
    (hy : ∀ i, IsQuantumState (Y i)) (hnz : Z 0 * Z 1 ≠ 0) (hny : Y 0 * Y 1 ≠ 0)
    (h₀ : ¬ LinearMap.range (Z 0).mulVecLin ≤ LinearMap.range (Z 1).mulVecLin)
    (h₁ : ¬ LinearMap.range (Z 1).mulVecLin ≤ LinearMap.range (Z 0).mulVecLin)
    (ha : 0 < a) (hb : 0 < b) (hcmp : AtCompare Z Y a b) (hm : HasMeet Y)
    {u : Charts (fcBlock Z a)} {v : Charts (fcBlock Y b)} {k₀ : ℕ}
    (supply : GridSupply u v k₀) (hr : 0 ≤ r) (hab : r*a < b) :
    EventuallyFloor (plainBlocks Z Y) r := by
  refine rate_of_samples hz hy hnz hny h₀ h₁ ha hb hcmp (k₁ := k₀) ?_ hr hab
  intro k hk kt g gp
  have kp : 0 < (k:ℝ) := Nat.cast_pos.mpr (by omega)
  apply samples_of_grid (fcBlock_state hz a) (fcBlock_state hy b) (hm.power b) u v
    (by positivity) gp
  intro M mp
  obtain ⟨N,hn,Γ,net⟩ := supply k hk kt (g/4) (by positivity) M mp
  refine ⟨N,hn,Γ,?_⟩
  intro i s hs
  rw [u.root_tensor (fcBlock_state hz a),v.root_tensor (fcBlock_state hy b)]
  simpa only [show 4*(g/4) = g by ring] using net i s hs

#check rate_from_grid
#check word_row
#check word_weight

end WordFixed
#print axioms WordFixed.HasMeet.power
#print axioms WordFixed.Charts.root_tensor
#print axioms WordFixed.GridSupply
#print axioms WordFixed.rate_from_grid
