import NxCrossScale

namespace NoncommutingTargetRates
open Matrix Finset QuantumCommon BlockDiagMemory QCert CentralTargetRates SupportCompletion
open DirectionalCalibration SymmetricCondition Filter Topology CatalystCenterPetz
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker ENNReal

variable {m n k l : ℕ} {r a : ℝ} {T I D : Type}
    [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D]
    {X : T → Sq I} {Y P : T → Sq D} {σ : Sq D} {A B : Set T}
local notation "W" => Fin m → D
local notation "R" => Fin n → I
variable [Fintype T] [DecidableEq T] [Nonempty T] [Nonempty D]

theorem cross_near (hx : ∀ i, IsQuantumState (X i)) (hy : ∀ i, IsQuantumState (Y i))
    (hσ : IsFaithfulState σ) (hr : 0 < r) (hf : ENNReal.ofReal r < freeRate X Y)
    {z : ℝ} (hz : 0 < z) (P : T → Sq D) (hp : ∀ i, P i * P i = P i)
    (hP : ∀ i, P i * Y i = Y i) :
    ∃ (n m l : ℕ) (F : CPMap (Fin n → I) (Fin m → D)),
      2 * (Fintype.card T * (l+1)) < m ∧ ‖1-F.krausSum‖ < z^n ∧
      ∀ i, RareProj (P i) m l * F.apply (Tens n (X i)) = F.apply (Tens n (X i)) := by
  obtain ⟨δ,hd,hℓ⟩ := cross_width (Fintype.card T)
  obtain ⟨a,ha,he⟩ := cross_scale hr hz
  obtain ⟨C,B,hC,hB,hw⟩ := linear_repair X hx P Y hp hP σ
  let q := δ/(Fintype.card T+1)
  have hq : 0 < q := by unfold q; positivity
  have hg := exp_error (A := a) hr hq (show 0 ≤ (Fintype.card T:ℝ)+1 by positivity) hC hB
  have hv : ∀ᶠ e : ℝ in 𝓝[>] 0, 0 < e := self_mem_nhdsWithin
  have hu : ∀ᶠ e : ℝ in 𝓝[>] 0, e < 1 :=
    eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds zero_lt_one)
  obtain ⟨e,he₀,he₁,hfit⟩ := (hv.and (hu.and hg)).exists
  have hmix : 1-e ∈ Set.Ioo (0:ℝ) 1 := ⟨sub_pos.mpr he₁,sub_lt_self _ he₀⟩
  have hnoisy := noisy_blocks hx hy hσ hr.le hf ⟨1-e,hmix⟩
  have ht : Tendsto (fun n : ℕ => ⌊r*n⌋₊) atTop atTop :=
    tendsto_nat_floor_atTop.comp (tendsto_natCast_atTop_atTop.const_mul_atTop hr)
  obtain ⟨n,hn,hm,hwidth,herr,V,hV⟩ := ((eventually_ge_atTop 1).and
    ((ht.eventually (eventually_ge_atTop 1)).and
      ((ht.eventually hℓ).and (hfit.and hnoisy)))).exists
  let m := ⌊r*n⌋₊
  let l := ⌊δ*m⌋₊
  obtain ⟨K,hK,hfix⟩ := hw n m ⌊q*m⌋₊ l hn (length_bound hd _ m) e he₀.le he₁.le V.toCPMap hV
  have hdist : ‖K-KCol V.toCPMap‖ ≤ Real.exp (-a*m) := hK.trans herr
  have hsmall : Real.exp (-a*m) ≤ 1 := Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ha.le) (Nat.cast_nonneg _))
  exact ⟨n,m,l,bundle K,hwidth,(bundle_effect V K hdist hsmall).trans_lt (he n hm),hfix⟩

end NoncommutingTargetRates
