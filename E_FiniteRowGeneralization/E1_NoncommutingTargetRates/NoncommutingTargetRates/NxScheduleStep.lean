import NxScheduleReady

namespace NoncommutingTargetRates
open Matrix Finset QuantumCommon BlockDiagMemory QCert CentralTargetRates SupportCompletion
open DirectionalCalibration SymmetricCondition Filter Topology CatalystCenterPetz
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker ENNReal

variable {m n b b₀ c h l g t N : ℕ} {r η C κ β ρ ε e d a s L : ℝ}
    {T I D : Type} [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D]
    [Preorder T] {X : T → Sq I} {Y Z P : T → Sq D} {σ : Sq D}
    {u : T} {γ : T → ℝ} {p : T → (Unit ⊕ T) → ℝ}
local notation "W" => Fin m → D
local notation "E" => Space m D Unit
variable [Fintype T] [DecidableEq T] [Nonempty T] [Nonempty D]

omit [Nonempty T] in
theorem schedule_step {Ω : T → Sq W}
    (hx : ∀ i, IsQuantumState (X i)) (hy : ∀ i, IsQuantumState (Y i))
    (hσ : IsQuantumState σ) (ho : ∀ i j, i ≤ j ↔
      LinearMap.range (Y i).mulVecLin ≤ LinearMap.range (Y j).mulVecLin)
    (hz' : ∀ i, IsQuantumState (Z i)) (hc : Exact (fun i => tensorPowerMat (X i) c) Z)
    (hf : Exact (fun i => tensorPowerMat (X i) N) Ω)
    (hΩ : ∀ i, LinearMap.range (Ω i).mulVecLin ≤ rareSpace (ScheduleProj Y i) m l)
    (hfit : ∀ i, SplitCost (Ω i - tensorPowerMat (mixedRows Y σ (1-e) i) m)
      (Real.exp (-L*m))) (he : 0 ≤ e) (he' : e ≤ 1)
    (hm : 3 ≤ m) (v : PathReady T D m l g h a ε γ u s)
    (hw : EncodersAt (ScheduleProj Y) m l g)
    (hz : SuppliedAt (ScheduleProj Y) Z m l b g)
    (hL : ∀ i, ∀ d : ℕ, d ≤ Fintype.card D → 1 + Real.log (γ i / d)⁻¹ ≤ L)
    (hp : ∀ i j, 0 ≤ p i j) (hs : ∀ i, ∑ j, p i j = 1)
    (ht : ∀ i j, Rep p i j ≠ 0 → j ≤ i)
    (hd : open scoped Matrix.Norms.Operator in ‖Rep p - 1‖ ≤ Real.exp (-a*m))
    (hr : Exact (fun i => tensorPowerMat (X i) t) (fun i => diagLaw (p i))) :
    ∃ V : T → Sq D, (∀ i, IsQuantumState (V i)) ∧
      (∀ i, LinearMap.range (V i).mulVecLin ≤ LinearMap.range (Y i).mulVecLin) ∧
      (∀ i, ‖Y i - V i‖ ≤ 2*e+2*ε) ∧
      plainBlocks X V (N+b*c+t) m := by
  have hvalid (i : T) : IsQuantumState (Ω i) := by
    obtain ⟨Φ,hΦ⟩ := hf
    rw [← hΦ]
    exact Φ.apply_isQuantumState (tensorPowerMat_isQuantumState (hx i) N)
  obtain ⟨F,B,hb,hgood,hfix⟩ := hz.realize hz'
  obtain ⟨A,hA,hB⟩ := chain_build v hp hs ht hd (schedule_equal ho) (schedule_sub ho)
    hvalid hΩ B hb hgood hw
  have hd' : open scoped Matrix.Norms.Operator in ‖Rep p - 1‖ ≤ 1/2 := by
    have hy' := (rep_small (v.choice.half u).le (v.choice.adj u).le v.large).1
    exact hd.trans (hy'.trans (by norm_num))
  obtain ⟨V,G,hv,hv',hn,heq⟩ := chain_exact A B hd' ht
    (P := ScheduleProj Y) (fun i => (ortho_spec (LinearMap.range (Y i).mulVecLin)).1)
    (schedule_sub ho) v.choice.pos (fun i => (v.choice.half i).le.trans (by norm_num))
    (fun i => (v.choice.small i).le) hL hm he he' hvalid hy hσ
    (fun i => (ortho_spec (LinearMap.range (Y i).mulVecLin)).2.2.symm) hfit hA hB
  refine ⟨V,hv,fun i => (hv' i).le,fun i => ?_,return_plain hf hc hz' hr F G (fun i => ?_)⟩
  · rw [norm_sub_rev]
    exact hn i
  · rw [← hfix]
    exact heq i

end NoncommutingTargetRates
