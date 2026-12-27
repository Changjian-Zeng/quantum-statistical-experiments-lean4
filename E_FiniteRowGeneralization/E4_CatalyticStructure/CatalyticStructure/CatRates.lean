import NoncommutingTargetRates

namespace CatalyticStructure
open Matrix QuantumCommon QCert BlockDiagMemory CatalystCenterPetz
open CentralTargetRates DirectionalCalibration NoncommutingTargetRates
open scoped ENNReal Kronecker
variable {T I D G : Type} [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D]
    [Fintype G] [DecidableEq G]

def CommonCatalytic (X : T → Sq I) (Y : T → Sq D) : Prop :=
  ∃ (G : Type) (_f : Fintype G) (_d : DecidableEq G) (K : T → Sq G),
    (∀ i, IsQuantumState (K i)) ∧
    (∀ i j, LinearMap.range (K i).mulVecLin = LinearMap.range (K j).mulVecLin) ∧
    Exact (fun i => X i ⊗ₖ K i) (fun i => Y i ⊗ₖ K i)

def commonCatalyticBlocks (X : T → Sq I) (Y : T → Sq D) (n m : ℕ) : Prop :=
  CommonCatalytic (fun i => tensorPowerMat (X i) n) (fun i => tensorPowerMat (Y i) m)

end CatalyticStructure

namespace CatalyticStructure
open Matrix QuantumCommon QCert BlockDiagMemory CatalystCenterPetz
open CentralTargetRates DirectionalCalibration NoncommutingTargetRates
open scoped ENNReal Kronecker ComplexOrder
variable {T I D G : Type} [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D]
    [Fintype G] [DecidableEq G]
variable {X : T → Sq I} {Y : T → Sq D}

theorem common_compress [Nonempty T] (h : CommonCatalytic X Y) :
    ∃ (G : Type) (_f : Fintype G) (_d : DecidableEq G) (K : T → Sq G),
      (∀ i, (K i).PosDef) ∧ (∀ i, (K i).trace = 1) ∧
      Exact (fun i => X i ⊗ₖ K i) (fun i => Y i ⊗ₖ K i) := by
  obtain ⟨G,_,_,K,hk,hs,he⟩ := h
  obtain ⟨d,V,hv,kv,vk⟩ := row_support_frame hk hs
  exact ⟨Fin d,inferInstance,inferInstance,V,fun i => (hv i).1,fun i => (hv i).2,
    (row_auxiliary_iff X Y kv vk).mp he⟩

end CatalyticStructure

namespace CatalyticStructure
open Matrix QuantumCommon QCert BlockDiagMemory CatalystCenterPetz
open CentralTargetRates DirectionalCalibration NoncommutingTargetRates
open scoped ENNReal Kronecker ComplexOrder
variable {T I D G : Type} [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D]
    [Fintype G] [DecidableEq G]
variable {X : T → Sq I} {Y : T → Sq D}

theorem ordinary_to_common (h : Exact X Y) : CommonCatalytic X Y := by
  let K : T → Sq Unit := fun _ => 1
  have hk : IsQuantumState (1 : Sq Unit) := ⟨PosSemidef.one,by simp⟩
  exact ⟨Unit,inferInstance,inferInstance,K,fun _ => hk,fun _ _ => rfl,
    exact_kron h (exact_id K)⟩

theorem ordinary_le_common (X : T → Sq I) (Y : T → Sq D) :
    asymptoticRateOf (plainBlocks X Y) ≤ asymptoticRateOf (commonCatalyticBlocks X Y) := by
  apply sSup_le_sSup
  rintro z ⟨r,⟨hr,h⟩,hz⟩
  refine ⟨r,⟨hr,?_⟩,hz⟩
  intro s hs
  obtain ⟨N,hN⟩ := h s hs
  refine ⟨N,fun n hn => ?_⟩
  obtain ⟨m,hm,hb⟩ := hN n hn
  exact ⟨m,hm,ordinary_to_common hb⟩

end CatalyticStructure

namespace CatalyticStructure
open Matrix QuantumCommon QCert BlockDiagMemory CatalystCenterPetz
open CentralTargetRates DirectionalCalibration NoncommutingTargetRates
open scoped ENNReal Kronecker ComplexOrder
variable {T I D G : Type} [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D]
    [Fintype G] [DecidableEq G]
open Filter Topology
variable {X : T → Sq I} {K : T → Sq G} [Fintype T] [DecidableEq T] [Nonempty T]

theorem classify_auxiliary (hx : ∀ i, IsQuantumState (X i)) (hi : Function.Injective X)
    (hk : ∀ i, IsFaithfulState (K i)) : Prepared X K := by
  obtain ⟨u⟩ := ‹Nonempty T›
  obtain ⟨m,hm⟩ := law_exists X
  let e := fun n : ℕ => (1/2:ℝ)^n
  let p := fun n => Blend m (e n)
  have he : Tendsto e atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hp (n : ℕ) : BasisLaw X (p n) :=
    blend_law hm ⟨pow_pos (by norm_num) _,pow_le_one₀ (by norm_num) (by norm_num)⟩
  let P := fun n => Matrix.of (fun i j : T => p n i (.inr j))
  let f := fun n i => p n i (.inl ())
  have hP : Tendsto P atTop (𝓝 1) := by
    refine tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => ?_
    have h := ((he.const_sub 1).mul_const (if j = i then 1 else 0)).add
      (he.mul_const (m i (.inr j)))
    simpa [P,p,Matrix.one_apply,eq_comm] using h
  have hf (i : T) : Tendsto (fun n => f n i) atTop (𝓝 0) := by
    simpa [f,p] using he.mul_const (m i (.inl ()))
  have hs (n : ℕ) (i : T) : (∑ j, P n i j) + f n i = 1 := by
    simpa [P,f,Fintype.sum_sum_type,add_comm] using (hp n).2.1 i
  have hr := faithful_same_range hk
  obtain ⟨n,B,hb,_,hB⟩ := (eventual_calibration (Y := K) (F := fun _ => K u)
    (fun i => (hk i).isQuantumState) (fun _ => (hk u).isQuantumState)
    (fun i => (hr u i).le) hP hf hs (fun _ i j _ => (hr j i).le)).exists
  obtain ⟨b,hb',h⟩ := law_prepared hx hi (hp n)
  refine ⟨b,hb',exact_trans h ?_⟩
  apply (diagonal_exact_iff (fun i a => (p n i a : ℂ)) K).mpr
  refine ⟨Sum.elim (fun _ => K u) B,?_,?_⟩
  · rintro (_|j)
    · exact (hk u).isQuantumState
    exact hb j
  intro i
  simpa [Fintype.sum_sum_type,P,f,add_comm] using hB i

end CatalyticStructure

namespace CatalyticStructure
open Matrix QuantumCommon QCert BlockDiagMemory CatalystCenterPetz
open CentralTargetRates DirectionalCalibration NoncommutingTargetRates
open scoped ENNReal Kronecker ComplexOrder
variable {T I D G : Type} [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D]
    [Fintype G] [DecidableEq G]
variable {X : T → Sq I} {Y : T → Sq D} [Fintype T] [Nonempty T]

theorem common_preparation (hx : ∀ i, IsQuantumState (X i)) (hy : ∀ i, IsQuantumState (Y i))
    (h : CommonCatalytic X Y) :
    ∃ (G : Type) (_f : Fintype G) (_d : DecidableEq G) (K : T → Sq G),
      (∀ i, IsFaithfulState (K i)) ∧ Prepared X K ∧
      Exact (fun i => X i ⊗ₖ K i) (fun i => Y i ⊗ₖ K i) := by
  classical
  obtain ⟨G,_,_,K,hk,ht,he⟩ := common_compress h
  have hf (i : T) : IsFaithfulState (K i) := ⟨hk i,ht i⟩
  let S := Set.range X
  let f : ↥S → T := fun s => Classical.choose s.property
  let g : T → ↥S := Set.rangeFactorization X
  let _ : Nonempty ↥S := (Set.range_nonempty X).to_subtype
  let _ : Fintype ↥S := Fintype.ofFinite _
  have hrep (s : ↥S) : X (f s) = s.val := Classical.choose_spec s.property
  have hi : Function.Injective (X ∘ f) := by
    intro a b e
    exact Subtype.ext ((hrep a).symm.trans (e.trans (hrep b)))
  have hsame (i : T) : X (f (g i)) = X i := hrep (g i)
  have htar (i : T) : Y (f (g i)) = Y i := row_faithful_cancel hx hy hf he (hsame i)
  obtain ⟨c,hc,Φ,hΦ⟩ := classify_auxiliary (fun s => hx (f s)) hi (fun s => hf (f s))
  obtain ⟨Ψ,hΨ⟩ := he
  refine ⟨G,inferInstance,inferInstance,fun i => K (f (g i)),fun i => hf _,
    ⟨c,hc,Φ,?_⟩,Ψ,?_⟩
  · intro i
    simpa only [Function.comp_apply,hsame] using hΦ (g i)
  · intro i
    simpa only [hsame,htar] using hΨ (f (g i))

theorem common_repeat (hx : ∀ i, IsQuantumState (X i)) (hy : ∀ i, IsQuantumState (Y i))
    {n m : ℕ} (hn : 0 < n) (h : commonCatalyticBlocks X Y n m) :
    ∃ c : ℕ, 0 < c ∧ ∀ a : ℕ, plainBlocks X Y (c+a*n) (a*m) := by
  obtain ⟨_,_,_,_,hk,hp,he⟩ := common_preparation
    (fun i => tensorPowerMat_isQuantumState (hx i) n)
    (fun i => tensorPowerMat_isQuantumState (hy i) m) h
  exact prepared_power_blocks hx hy (fun i => (hk i).isQuantumState) hn hp he

theorem common_block_bound (hx : ∀ i, IsQuantumState (X i)) (hy : ∀ i, IsQuantumState (Y i))
    {n m : ℕ} (hn : 0 < n) (hm : 0 < m) (h : commonCatalyticBlocks X Y n m) :
    ∀ r ∈ upperBounds (blockSlopes (plainBlocks X Y)), (m:ℝ)/n ≤ r := by
  obtain ⟨_,_,_,_,hk,hp,he⟩ := common_preparation
    (fun i => tensorPowerMat_isQuantumState (hx i) n)
    (fun i => tensorPowerMat_isQuantumState (hy i) m) h
  exact prepared_power_bound hx hy (fun i => (hk i).isQuantumState) hn hm hp he

end CatalyticStructure

namespace CatalyticStructure
open Matrix QuantumCommon QCert BlockDiagMemory CatalystCenterPetz
open CentralTargetRates DirectionalCalibration NoncommutingTargetRates
open scoped ENNReal Kronecker ComplexOrder
variable {T I D G : Type} [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D]
    [Fintype G] [DecidableEq G]
variable {X : T → Sq I} {Y : T → Sq D} [Fintype T]

theorem common_upper_bounds [Nonempty T] (hx : ∀ i, IsQuantumState (X i))
    (hy : ∀ i, IsQuantumState (Y i)) :
    upperBounds (blockSlopes (commonCatalyticBlocks X Y)) =
      upperBounds (blockSlopes (plainBlocks X Y)) := by
  ext r
  constructor
  · rintro hr _ ⟨n,m,hn,h,rfl⟩
    exact hr ⟨n,m,hn,ordinary_to_common h,rfl⟩
  rintro hr _ ⟨n,m,hn,h,rfl⟩
  rcases Nat.eq_zero_or_pos m with e|hm
  · subst m
    exact hr ⟨n,0,hn,(plain_stable X Y (fun i => (hx i).2) (fun i => (hy i).2)).empty n,rfl⟩
  exact common_block_bound hx hy hn hm h r hr

theorem common_rate_eq_plain [Nonempty D] (hx : ∀ i, IsQuantumState (X i))
    (hy : ∀ i, IsQuantumState (Y i)) :
    asymptoticRateOf (commonCatalyticBlocks X Y) = asymptoticRateOf (plainBlocks X Y) := by
  refine le_antisymm ?_ (ordinary_le_common X Y)
  cases isEmpty_or_nonempty T with
  | inl h => rw [(rate_empty hx hy).1]; exact le_top
  | inr h =>
    rw [rate_eq_blocks (plain_stable X Y (fun i => (hx i).2) (fun i => (hy i).2))]
    let u := sSup (ENNReal.ofReal '' blockSlopes (plainBlocks X Y))
    change _ ≤ u
    by_cases hu : u = ⊤
    · rw [hu]
      exact le_top
    have hb : u.toReal ∈ upperBounds (blockSlopes (commonCatalyticBlocks X Y)) := by
      rw [common_upper_bounds hx hy]
      intro r hr
      apply (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).mp
      rw [ENNReal.ofReal_toReal hu]
      exact le_sSup ⟨r,hr,rfl⟩
    apply sSup_le
    rintro _ ⟨r,⟨_,hr⟩,rfl⟩
    refine (ENNReal.ofReal_le_ofReal ?_).trans (ENNReal.ofReal_toReal hu).le
    by_contra! hlt
    obtain ⟨s,hs,hs'⟩ := exists_between hlt
    obtain ⟨n,hn⟩ := hr s hs'
    obtain ⟨m,hm,hb'⟩ := hn (n+1) (Nat.le_succ _)
    exact hs.not_ge (((le_div_iff₀ (Nat.cast_pos.mpr (Nat.succ_pos n))).mpr hm).trans
      (hb ⟨n+1,m,Nat.succ_pos _,hb',rfl⟩))

end CatalyticStructure

namespace CatalyticStructure
open Matrix QuantumCommon QCert BlockDiagMemory CatalystCenterPetz
open CentralTargetRates DirectionalCalibration NoncommutingTargetRates
open scoped ENNReal Kronecker ComplexOrder
variable {T I D G : Type} [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D]
    [Fintype G] [DecidableEq G]
variable {X : T → Sq I} {Y : T → Sq D} {τ : Sq I} {σ : Sq D}
    [Nonempty I] [Nonempty D] [Fintype T] [DecidableEq T]

theorem common_catalytic_rate (hx : ∀ i, IsQuantumState (X i))
    (hy : ∀ i, IsQuantumState (Y i)) (hτ : IsFaithfulState τ) (hσ : IsFaithfulState σ) :
    asymptoticRateOf (commonCatalyticBlocks X Y) = asymptoticRateOf (plainBlocks X Y) ∧
    asymptoticRateOf (plainBlocks X Y) = freeRate X Y ∧
    freeRate X Y = ⨅ b : Set.Ioo (0:ℝ) 1, ⨆ t : Set.Ioo (0:ℝ) 1,
        PacketSystems.arcInf (PacketSystems.inside hx hτ t) (PacketSystems.inside hy hσ b) :=
  ⟨common_rate_eq_plain hx hy,noncommuting_target_rate hx hy hτ hσ⟩

end CatalyticStructure
