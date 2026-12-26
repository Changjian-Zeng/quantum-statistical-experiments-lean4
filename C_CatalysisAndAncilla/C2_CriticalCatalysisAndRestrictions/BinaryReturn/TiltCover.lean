import TiltKernel

noncomputable section
namespace AngleAssembly
open Matrix QuantumFlags FlagAngles FlagSplice FlagMixture Real Filter Topology
open scoped ComplexOrder MatrixOrder Kronecker
set_option maxHeartbeats 1900000


theorem schedule {K : Type} [Fintype K] {R : K → Type} [∀ i, Fintype (R i)]
    (s : K → ℝ) (h : ∀ i, R i → ℝ) {b C : ℝ} (hb : 1 < b) (bc : b < C)
    (ρ : PartitionOfUnity K ℝ FlagSplice.segment)
    (v : ∀ i r, ∀ t ∈ tsupport (ρ i), Valid (s i) (h i r) (oriented (s i) (h i r)) b t) :
    Nonempty (Schedule K R s h C) := by
  let δ := (C-b) / (Fintype.card K + 1 : ℝ)
  have hd : 0 < δ := div_pos (sub_pos.mpr bc) (by positivity)
  let z := fun i r => oriented (s i) (h i r)
  have a : ∀ᶠ n in atTop, ∀ i r, ∀ j, routes ρ i (s i) (h i r) (z i r) b δ n j :=
    eventually_all.mpr fun i => eventually_all.mpr fun r => open_routes (v i r) hd
  obtain ⟨n,g,hn⟩ := (a.and (eventually_gt_atTop 0)).exists
  let J := Fin (n+1)
  let S := fun a => ∑ j : J, arc a n j.val
  have hp (a : ℝ) : 0 < S a := Finset.sum_pos (fun _ _ => exp_pos _) Finset.univ_nonempty
  have t (j : J) : radial n j.val ∈ FlagSplice.segment := by
    unfold radial
    exact ⟨by positivity,div_le_one_of_le₀ (by exact_mod_cast Nat.le_of_lt_succ j.isLt)
      (Nat.cast_nonneg _)⟩
  refine ⟨⟨J,fun a j => (S a)⁻¹ * arc a n j.val,fun i j => wt ρ i n j.val,
    fun i j => b * wt ρ i n j.val + δ,fun i r => send ρ i (z i r),
    fun a j => mul_pos (inv_pos.mpr (hp a)) (exp_pos _),?_,?_,fun i r => send_pos _ _ _,
    fun j => partition_sum ρ (t j),?_,fun i r j => send_sum (g i r j),?_⟩⟩
  · intro a
    rw [← Finset.mul_sum]
    exact inv_mul_cancel₀ (hp a).ne'
  · intro i k
    exact add_nonneg (mul_nonneg (zero_le_one.trans hb.le) (ρ.nonneg _ _)) hd.le
  · intro k
    have l : ∑ i, wt ρ i n k.val = 1 := partition_sum ρ (t k)
    rw [Finset.sum_add_distrib,← Finset.mul_sum,l,mul_one,Finset.sum_const,nsmul_eq_mul,
      Finset.card_univ]
    have w : ((Fintype.card K : ℝ)+1)*δ = C-b :=
      mul_div_cancel₀ _ (by positivity : (Fintype.card K : ℝ)+1 ≠ 0)
    linarith
  intro a ha i r k
  simp only [mul_assoc,← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (send_bound (g i r) hn (zero_lt_one.trans hb) hd k a ha)
    (inv_pos.mpr (hp a)).le

theorem finite_schedule {R : FlagSplice.segment → Type} [∀ i, Fintype (R i)]
    (h : ∀ i, R i → ℝ) {C : ℝ} (hc : 1 < C) :
    ∃ F : Finset FlagSplice.segment, Nonempty (Schedule (↥F) (fun i => R i.val)
      (fun i => i.val.val) (fun i => h i.val) C) := by
  classical
  obtain ⟨b,hb,bc⟩ := exists_between hc
  let W (i : FlagSplice.segment) := ⋂ r, {t | Valid i.val (h i r) (oriented i.val (h i r)) b t}
  have o (i : FlagSplice.segment) : IsOpen (W i) := isOpen_iInter_of_finite fun r => valid_open _ _ _ _
  have e : FlagSplice.segment ⊆ ⋃ i, W i := fun t ht => Set.mem_iUnion.mpr
    ⟨⟨t,ht⟩,Set.mem_iInter.mpr fun r => valid_self _ _ hb⟩
  obtain ⟨F,f⟩ := (isCompact_Icc (a:=(0:ℝ)) (b:=1)).elim_finite_subcover W o e
  have cov : FlagSplice.segment ⊆ ⋃ i : F, W i.val := by
    intro t ht
    obtain ⟨i,hi,k⟩ := Set.mem_iUnion₂.mp (f ht)
    exact Set.mem_iUnion.mpr ⟨⟨i,hi⟩,k⟩
  obtain ⟨ρ,p⟩ := PartitionOfUnity.exists_isSubordinate isClosed_Icc
    (fun i : F => W i.val) (fun i => o i.val) cov
  exact ⟨F,schedule _ _ hb bc ρ fun i r t ht => Set.mem_iInter.mp (p i ht) r⟩

end AngleAssembly