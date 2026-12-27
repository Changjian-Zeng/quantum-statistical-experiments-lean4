import DcLimit
import DcBlocks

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
theorem reset_radius (hm : BasisLaw X m) (hy : ∀ i, IsQuantumState (Y i))
    (hs : ∀ i j, LinearMap.range (X i).mulVecLin ≤ LinearMap.range (X j).mulVecLin →
      LinearMap.range (Y i).mulVecLin ≤ LinearMap.range (Y j).mulVecLin) :
    ∃ r : ℝ, 0 < r ∧ r ≤ 1 ∧ ∀ u δ : ℝ, 0 < u → u < r → 0 ≤ δ → δ < r →
    ∀ Z : T → Sq J, ‖Z‖ < r → (∀ i, (Z i).IsHermitian) → (∀ i, (Z i).trace = 0) →
    (∀ i, LinearMap.range (Z i).mulVecLin ≤ LinearMap.range (Y i).mulVecLin) →
    IsUnit (Win (Blend m u)).det ∧ ∀ i, IsQuantumState (ResetRows m Y u δ Z i) := by
  let S : Set Args := {x | x.1 ∈ Set.Ioc (0:ℝ) 1 ∧ (∀ i, (x.2.2 i).IsHermitian) ∧
    (∀ i, (x.2.2 i).trace = 0) ∧
    ∀ i, LinearMap.range (x.2.2 i).mulVecLin ≤ LinearMap.range (Y i).mulVecLin}
  let l := 𝓝[S] (0 : Args)
  let W (x : Args) := ResetRows m Y x.1 x.2.1 x.2.2
  have hi : ∀ᶠ x in l, IsUnit (Win (Blend m x.1)).det :=
    (win_unit m).filter_mono nhdsWithin_le_nhds
  have h (i : T) : ∀ᶠ x in l, IsQuantumState (W x i) := by
    let U := diagLaw (m i) ⊗ₖ Y i
    have hd := law_state hm i
    have hu : IsQuantumState U :=
      ⟨hd.1.kronecker (hy i).1, by rw [show U = _ from rfl,trace_kronecker,hd.2,(hy i).2,mul_one]⟩
    have hq : ∀ᶠ x in l, Exact (noisyLetter (ι := Unit)) (fun _ => W x i) := by
      apply support_letter_neighborhood hu
      · filter_upwards [self_mem_nhdsWithin,hi] with x hx hinv _
        obtain ⟨h₁,h₂,h₃,h₄⟩ := hx
        exact ⟨reset_hermitian m (fun j => (hy j).1.isHermitian) h₂ _ _ _,
          reset_trace hm hy h₃ h₁ hinv _ _, reset_range hm hs h₄ h₁ hinv _⟩
      · exact fun _ => (reset_limit m Y i).mono_left nhdsWithin_le_nhds
    filter_upwards [hq] with x hx
    obtain ⟨Φ,hΦ⟩ := hx
    have hstate := Φ.apply_isQuantumState (noisy_letter_faithful ()).isQuantumState
    rw [hΦ] at hstate
    exact hstate
  obtain ⟨ε,hε,h⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp
    (hi.and (eventually_all.mpr h)))
  refine ⟨min 1 ε,lt_min zero_lt_one hε,min_le_left _ _,?_⟩
  intro u δ hu hu' hδ hδ' Z hz h₂ h₃ h₄
  apply h (y := (u,δ,Z)) _ ⟨⟨hu,(lt_min_iff.mp hu').1.le⟩,h₂,h₃,h₄⟩
  rw [dist_zero_right,Prod.norm_def,Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_pos hu,abs_of_nonneg hδ]
  exact max_lt (lt_min_iff.mp hu').2 (max_lt (lt_min_iff.mp hδ').2 (lt_min_iff.mp hz).2)

end DirectionalCalibration
