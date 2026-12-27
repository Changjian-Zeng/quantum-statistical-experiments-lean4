import DcScale
import DcReserveOrder

namespace DirectionalCalibration
open QuantumCommon Matrix QCert BlockDiagMemory Filter Topology Finset
open scoped ComplexOrder MatrixOrder Kronecker
variable {T I J : Type} [Fintype T] [DecidableEq T] [Fintype I] [DecidableEq I]
  [Fintype J] [DecidableEq J] {X : T → Sq I} {Y V : T → Sq J}
local notation "Tag" => (Unit ⊕ T)
variable {m : T → (Unit ⊕ T) → ℝ} {u δ : ℝ} {Z : T → Sq J}
local notation "Miss" => (Matrix.single (Sum.inl () : Tag) (Sum.inl ()) (1 : ℂ))
local notation "Mat" => (Matrix T T ℝ)
local notation "Args" => (ℝ × ℝ × (T → Sq J))
open scoped Matrix.Norms.L2Operator
variable [Nonempty J]

omit [DecidableEq I] in
theorem calibrate_near (hm : BasisLaw X m) (hy : ∀ i, IsQuantumState (Y i))
    (hs : ∀ i j, LinearMap.range (X i).mulVecLin ≤ LinearMap.range (X j).mulVecLin →
      LinearMap.range (Y i).mulVecLin ≤ LinearMap.range (Y j).mulVecLin) :
    ∃ r : ℝ, 0 < r ∧ r ≤ 1 ∧ ∀ (V : T → Sq J) (d : ℝ), 0 ≤ d →
      2/r*d ≤ r/2 → (∀ i, IsQuantumState (V i)) →
      (∀ i, LinearMap.range (V i).mulVecLin ≤ LinearMap.range (Y i).mulVecLin) →
      (∀ i, ‖Y i - V i‖ ≤ d) → ∀ u : ℝ, 0 < u → u < r →
      Exact (fun i => diagLaw (Blend m u i) ⊗ₖ V i)
        (fun i => diagLaw (Blend m (u+2/r*d) i) ⊗ₖ Y i) := by
  obtain ⟨r,hr,h₁,h⟩ := reset_radius hm hy hs
  refine ⟨r,hr,h₁,?_⟩
  intro V d hd hδ hv hv' hd' u hu hu'
  obtain ⟨Z,hz,hz₁,hz₂,hz₃,he⟩ := scaled_change hy hv hv' hr hd hd'
  have hδ₀ : 0 ≤ 2/r*d := by positivity
  obtain ⟨hinv,hw⟩ := h u _ hu hu' hδ₀ (by linarith) Z hz hz₁ hz₂ hz₃
  subst V
  exact calibration_step _ Y (Blend m u) (Blend m (u+2/r*d)) _ _ hv hw hδ₀
    (by linarith) (row_identity m Y Z _ _ hinv)

theorem fixed_calibration (hx : ∀ i, IsQuantumState (X i)) (hi : Function.Injective X)
    (hy : ∀ i, IsQuantumState (Y i))
    (hs : ∀ i j, LinearMap.range (X i).mulVecLin ≤ LinearMap.range (X j).mulVecLin →
      LinearMap.range (Y i).mulVecLin ≤ LinearMap.range (Y j).mulVecLin) :
    ∃ C ε : ℝ, 0 < C ∧ 0 < ε ∧ ∀ (V : T → Sq J) (d : ℝ), 0 ≤ d → d ≤ ε →
      (∀ i, IsQuantumState (V i)) →
      (∀ i, LinearMap.range (V i).mulVecLin ≤ LinearMap.range (Y i).mulVecLin) →
      (∀ i, ‖Y i - V i‖ ≤ d) → ∀ k : ℕ, ∃ a : ℕ, (a:ℝ) ≤ C * (k*d+1) ∧
      Exact (fun i => tensorPowerMat (X i) a ⊗ₖ tensorPowerMat (V i) k)
        (fun i => tensorPowerMat (Y i) k) := by
  obtain ⟨m,hm⟩ := law_exists X
  obtain ⟨r,hr,h₁,h⟩ := calibrate_near hm hy hs
  obtain ⟨b,hb,hb'⟩ := local_batches (J := J) hx hi hm hr h₁
  let B := (b:ℝ) * (2/(r/2)+1)
  have hB : 0 < B := by unfold B; positivity
  refine ⟨B * (2/r+1),r/2/(2/r),by positivity,by positivity,?_⟩
  intro V d hd hd' hv hv' hh k
  have hu : 2/r*d ≤ r/2 := by
    rw [mul_comm]
    exact (le_div_iff₀ (by positivity)).mp hd'
  obtain ⟨a,ha,he⟩ := hb' V Y _ (by positivity) hu (h V d hd hu hv hv' hh) k
  refine ⟨a,ha.trans ?_,he⟩
  rw [mul_assoc B]
  apply mul_le_mul_of_nonneg_left _ hB.le
  nlinarith [show 0 ≤ 2/r by positivity,show 0 ≤ (k:ℝ)*d by positivity]

end DirectionalCalibration
