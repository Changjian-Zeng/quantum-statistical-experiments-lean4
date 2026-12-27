import CatKernel
import CatRealize
import CatRates

namespace CatalyticStructure
open Matrix QuantumCommon BlockDiagMemory QCert NoncommutingTargetRates SymmetricCondition
open scoped MatrixOrder ComplexOrder Kronecker
variable {I D G T S : Type} [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D]
  [Fintype G] [DecidableEq G] {A B P : Sq I} {E F Q : Sq D} {J M K N : Sq G}
  {X : T → Sq I} {Y : T → Sq D}
variable {W C Z ρ : Sq G} {p : T → ℝ} {U : CPTPMap (I × G) (D × G)}
  {H : T → Sq G}

theorem kernel_gram :
    ∀ {I D T : Type} [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D]
    [Fintype T] [DecidableEq T] {X : T → Sq I} {Y : T → Sq D}
    {P A B : Sq I} {Q : Sq D},
    CommonCatalytic X Y → (∀ i, IsQuantumState (X i)) → (∀ i, IsQuantumState (Y i)) →
    ∀ o : T, Anchor.KernelProj (X o) P → Anchor.KernelProj (Y o) Q →
    A.PosSemidef → A.trace = 1 → ∀ p : T → ℝ, (∀ i, P * X i * P = p i • A) → Pin A B →
    ∃ E F : Sq D, E.PosSemidef ∧ E.trace.re ≤ 1 ∧ Q * E = E ∧
      (∀ i, Q * Y i * Q = p i • E) ∧ Pin E F ∧ (∀ i, Y i * Q * F * E = Y i * Q) ∧
      (Matrix.of fun i j => trace (Y i * Q * F * (Y j * Q)ᴴ)) ≤
      (Matrix.of fun i j => trace (X i * P * B * (X j * P)ᴴ)) := by
  intro I D T _ _ _ _ _ _ X Y P A B Q h hx hy o hp hq ha ht p hg hb
  have hn (i : T) : 0 ≤ p i := by
    have hi := (hx i).1.conjTranspose_mul_mul_same P
    rw [hp.1.eq,hg] at hi
    have hti := (Complex.nonneg_iff.mp hi.trace_nonneg).1
    simpa only [trace_smul,ht,Complex.real_smul,mul_one,Complex.ofReal_re] using hti
  by_cases hpos : ∃ i, 0 < p i
  · obtain ⟨i,hi⟩ := hpos
    obtain ⟨E,F,hE,hle,hqE,he,hF,hr,_,_,_,hc⟩ :=
      kernel_active h hx hy o hp hq ha ht hb id i hi hn hg (fun _ => 1)
    refine ⟨E,F,hE,hle,hqE,he,hF,hr,?_⟩
    simpa only [id_eq,one_smul] using hc
  let _ : Nonempty T := ⟨o⟩
  obtain ⟨G,_,_,H,hk,ht',U,hu⟩ := common_compress h
  have hz (i : T) : p i = 0 := le_antisymm (le_of_not_gt fun hi => hpos ⟨i,hi⟩) (hn i)
  have z (i : T) := zero_mass hx hk hu hp hq i (ht' i) (by rw [hg,hz,zero_smul])
  refine ⟨0,0,PosSemidef.zero,by simp,Matrix.mul_zero _,?_,?_,?_,?_⟩
  · intro i
    rw [Matrix.mul_assoc,(z i).2,Matrix.mul_zero,smul_zero]
  · exact ⟨PosSemidef.zero,by simp,by simp,rfl⟩
  · intro i
    rw [(z i).2,Matrix.mul_zero]
  · simp only [fun i => (z i).1,fun i => (z i).2,Matrix.zero_mul,trace_zero,le_refl]

end CatalyticStructure

namespace CatalyticStructure
open Matrix Finset QuantumCommon BlockDiagMemory QCert NoncommutingTargetRates SymmetricCondition
open scoped Kronecker MatrixOrder ComplexOrder Matrix.Norms.L2Operator
variable {T I D J : Type} [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D]
    [Fintype J] [DecidableEq J] {X : T → Sq I} {Y : T → Sq D}
    {f : I → ℂ} {y : D → ℂ} {E : Sq D}

omit [DecidableEq I] in
theorem gram_kernel (A : Sq I) : Anchor.KernelProj A (Ortho (LinearMap.ker A.mulVecLin)) := by
  obtain ⟨ha,he,hr⟩ := ortho_spec (LinearMap.ker A.mulVecLin)
  refine ⟨ha,?_,?_⟩
  · apply Matrix.mulVec_injective
    funext x
    rw [← Matrix.mulVec_mulVec,zero_mulVec]
    exact LinearMap.mem_ker.mp (hr.le ⟨x,rfl⟩)
  intro x hx
  obtain ⟨z,rfl⟩ := hr.ge (show x ∈ LinearMap.ker A.mulVecLin from hx)
  rw [mulVecLin_apply,mulVec_mulVec,he]

omit [DecidableEq I] in
theorem gram_pure_idem (hf : star f ⬝ᵥ f = 1) : vecProj f * vecProj f = vecProj f := by
  rw [vecProj,vecMulVec_mul_vecMulVec,hf,one_smul]

theorem gram_pure_kernel (hy : star y ⬝ᵥ y = 1) :
    Anchor.KernelProj (vecProj y) (GramQ y) := by
  refine ⟨gram_q_adj y,?_,?_⟩
  · change vecProj y * (1 - vecProj y) = 0
    rw [Matrix.mul_sub,Matrix.mul_one,gram_pure_idem hy,sub_self]
  intro v hv
  change (1 - vecProj y) *ᵥ v = v
  rw [sub_mulVec,one_mulVec,hv,sub_zero]

omit [DecidableEq I] in
theorem gram_outer {A P M : Sq I} (ha : A.IsHermitian) (hm : M.IsHermitian)
    (hp : Anchor.KernelProj A P) (hf : star f ⬝ᵥ f = 1) (hz : A *ᵥ f = 0)
    (hs : LinearMap.range M.mulVecLin ≤
      LinearMap.range A.mulVecLin ⊔ Submodule.span ℂ ({f} : Set (I → ℂ))) :
    M * P = M * vecProj f ∧ P * M * P = GramP f M • vecProj f := by
  have hpz : P * A = 0 := by
    simpa only [conjTranspose_mul,hp.1.eq,ha.eq,conjTranspose_zero] using
      congrArg Matrix.conjTranspose hp.2.1
  have hv := (vecProj_posSemidef f).isHermitian
  have hvz : vecProj f * A = 0 := by
    have h : A * vecProj f = 0 := by rw [vecProj,mul_vecMulVec,hz]; simp
    simpa only [conjTranspose_mul,hv.eq,ha.eq,conjTranspose_zero] using
      congrArg Matrix.conjTranspose h
  have hvf : vecProj f *ᵥ f = f := by
    rw [vecProj,vecMulVec_mulVec,hf]
    exact one_smul _ _
  have he : P * M = vecProj f * M := by
    apply Matrix.mulVec_injective
    funext x
    rw [← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec]
    obtain ⟨a,⟨v,rfl⟩,b,hb,h⟩ := Submodule.mem_sup.mp
      (hs (show M *ᵥ x ∈ LinearMap.range M.mulVecLin from ⟨x,rfl⟩))
    obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp hb
    rw [← h,mulVecLin_apply,mulVec_add,mulVec_add,mulVec_mulVec,mulVec_mulVec,
      hpz,hvz,mulVec_smul,mulVec_smul,hp.2.2 f hz,hvf]
  have hd : M * P = M * vecProj f := by
    simpa only [conjTranspose_mul,hp.1.eq,hm.eq,hv.eq] using congrArg Matrix.conjTranspose he
  refine ⟨hd,?_⟩
  rw [he,Matrix.mul_assoc,hd,← Matrix.mul_assoc,vecProj,vecMulVec_mul,
    vecMulVec_mul_vecMulVec,vecMulVec_smul,← dotProduct_mulVec]

theorem single_necessary [Fintype T] [DecidableEq T]
    (hx : ∀ i, IsQuantumState (X i)) (hY : ∀ i, IsQuantumState (Y i))
    (o : T) (hf : star f ⬝ᵥ f = 1) (hz : X o *ᵥ f = 0)
    (hy : star y ⬝ᵥ y = 1) (ho : Y o = vecProj y)
    (hs : ∀ i, LinearMap.range (X i).mulVecLin ≤
      LinearMap.range (X o).mulVecLin ⊔ Submodule.span ℂ ({f} : Set (I → ℂ)))
    (h : CommonCatalytic X Y) : ∃ E, GramTest X Y f y E := by
  let P := Ortho (LinearMap.ker (X o).mulVecLin)
  have hp : Anchor.KernelProj (X o) P := gram_kernel _
  have hq : Anchor.KernelProj (Y o) (GramQ y) := ho ▸ gram_pure_kernel hy
  have he := gram_pure_idem hf
  have hb : Pin (vecProj f) (vecProj f) :=
    ⟨vecProj_posSemidef f,by rw [he,he],by rw [he,he],rfl⟩
  have ht : trace (vecProj f) = 1 := by rw [vecProj,trace_vecMulVec,dotProduct_comm,hf]
  have hx' (i : T) := gram_outer (hx o).1.isHermitian (hx i).1.isHermitian hp hf hz (hs i)
  let p (i : T) := (GramP f (X i)).re
  have hp' (i : T) : (p i : ℂ) = GramP f (X i) :=
    Complex.ext rfl (Complex.nonneg_iff.mp ((hx i).1.dotProduct_mulVec_nonneg f)).2
  have hg (i : T) : P * X i * P = p i • vecProj f := by
    rw [(hx' i).2,← Complex.coe_smul,hp']
  obtain ⟨E,F,hE,htr,hqE,hrow,hpin,hr,hcmp⟩ :=
    kernel_gram h hx hY o hp hq (vecProj_posSemidef _) ht p hg hb
  have hd : GramData X Y f y E := by
    refine ⟨hqE,fun i => ?_⟩
    rw [hrow,← Complex.coe_smul,hp']
  have hm (i : T) := (hx' i).1
  have hm' (i : T) : X i * P * vecProj f = X i * vecProj f := by
    rw [hm,Matrix.mul_assoc,he]
  refine ⟨E,gram_compare hf hy hE htr hd hpin.psd hpin.aba hr ?_⟩
  simpa only [hm',hm,Matrix.mul_assoc (X _) (vecProj f) (vecProj f),he] using hcmp

end CatalyticStructure

namespace CatalyticStructure
open Matrix Finset QuantumCommon BlockDiagMemory QCert NoncommutingTargetRates SymmetricCondition
open scoped Kronecker MatrixOrder ComplexOrder Matrix.Norms.L2Operator
variable {T I D J : Type} [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D]
    [Fintype J] [DecidableEq J] {X : T → Sq I} {Y : T → Sq D}
    {f : I → ℂ} {y : D → ℂ} {E : Sq D}

theorem CommonCatalytic.range_mono (h : CommonCatalytic X Y)
    (hx : ∀ i, IsQuantumState (X i)) (hY : ∀ i, IsQuantumState (Y i)) {i j : T}
    (hs : LinearMap.range (X i).mulVecLin ≤ LinearMap.range (X j).mulVecLin) :
    LinearMap.range (Y i).mulVecLin ≤ LinearMap.range (Y j).mulVecLin := by
  obtain ⟨G,_,_,K,hk,he,hc⟩ := h
  refine layer_exact_range ?_ (exact_drop Y K fun t => (hk t).2)
    (layer_exact_range ?_ hc (layer_range_kron hs (he i j).le))
  · exact fun t => ⟨(hY t).1.kronecker (hk t).1,by
      rw [trace_kronecker,(hY t).2,(hk t).2,mul_one]⟩
  exact fun t => ⟨(hx t).1.kronecker (hk t).1,by
    rw [trace_kronecker,(hx t).2,(hk t).2,mul_one]⟩

theorem pure_inside (hx : ∀ i, IsQuantumState (X i)) (hY : ∀ i, IsQuantumState (Y i))
    (o : T) (hy : star y ⬝ᵥ y = 1) (ho : Y o = vecProj y)
    (hs : ∀ i, LinearMap.range (X i).mulVecLin ≤ LinearMap.range (X o).mulVecLin) :
    (CommonCatalytic X Y ↔ Exact X Y) ∧ (Exact X Y ↔ ∀ i, Y i = Y o) := by
  have hc (h : CommonCatalytic X Y) (i : T) : Y i = Y o := by
    obtain ⟨C,hC⟩ := Anchor.factorCols (h.range_mono hx hY (hs i))
    have hz : GramQ y * Y i = 0 := by
      rw [← hC,ho,← Matrix.mul_assoc]
      change (1 - vecProj y) * vecProj y * C = 0
      rw [Matrix.sub_mul,Matrix.one_mul,gram_pure_idem hy,sub_self,Matrix.zero_mul]
    have hz' : Y i * GramQ y = 0 := by
      simpa only [conjTranspose_mul,gram_q_adj,(hY i).1.isHermitian.eq,conjTranspose_zero]
        using congrArg Matrix.conjTranspose hz
    rw [ho]
    simpa only [hz,hz',Matrix.zero_mul,trace_zero,(hY i).2,sub_zero,one_smul,
      vecMul_zero,vecMulVec_zero,conjTranspose_zero,add_zero] using
      gram_rebuild hy (hY i).1.isHermitian
  have he (h : ∀ i, Y i = Y o) : Exact X Y := by
    obtain ⟨Φ,hΦ⟩ := constant_state_channel I _ (hY o)
    exact ⟨Φ,fun i => by rw [hΦ,(hx i).2,one_smul,h i]⟩
  exact ⟨⟨fun h => he (hc h),ordinary_to_common⟩,⟨fun h => hc (ordinary_to_common h),he⟩⟩

end CatalyticStructure

namespace CatalyticStructure
open Matrix Finset QuantumCommon BlockDiagMemory QCert NoncommutingTargetRates SymmetricCondition
open scoped Kronecker MatrixOrder ComplexOrder Matrix.Norms.L2Operator
variable {T I D J : Type} [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D]
    [Fintype J] [DecidableEq J] {X : T → Sq I} {Y : T → Sq D}
    {f : I → ℂ} {y : D → ℂ} {E : Sq D}

omit [DecidableEq I] in
theorem gram_schur_rev {G : Sq I} {R : Matrix I D ℂ} {F : Sq D}
    (h : (fromBlocks G R Rᴴ E).PosSemidef) (hp : Pin E F) :
    R*F*E = R ∧ R*F*Rᴴ ≤ G := by
  obtain ⟨A,B,hg,hr,he⟩ := gram_factor h
  have hk : Bᴴ * (F * E - 1) = 0 := by
    apply Matrix.conjTranspose_mul_self_eq_zero.mp
    rw [conjTranspose_mul,conjTranspose_conjTranspose,Matrix.mul_assoc,
      ← Matrix.mul_assoc B,← he,Matrix.mul_sub,← Matrix.mul_assoc,hp.aba,Matrix.mul_one,
      sub_self,Matrix.mul_zero]
  have hh : R * F * E = R := by
    rw [Matrix.mul_sub,Matrix.mul_one,sub_eq_zero] at hk
    rw [hr,Matrix.mul_assoc,Matrix.mul_assoc,hk]
  refine ⟨hh,?_⟩
  have hn := posSemidef_self_mul_conjTranspose (A - R*F*B)
  have ha : B * Aᴴ = Rᴴ := by rw [hr,conjTranspose_mul,conjTranspose_conjTranspose]
  have hz : (A - R*F*B) * Bᴴ = 0 := by
    rw [Matrix.sub_mul,Matrix.mul_assoc _ B,← he,← hr,hh,sub_self]
  rw [conjTranspose_sub,conjTranspose_mul,Matrix.mul_sub,← Matrix.mul_assoc _ Bᴴ,
    hz,Matrix.zero_mul,sub_zero,Matrix.sub_mul,← hg,Matrix.mul_assoc _ B,ha] at hn
  exact Matrix.le_iff.mpr hn

omit [DecidableEq D] in
theorem gram_trace_bound (hf : star f ⬝ᵥ f = 1) (hg : (GramG f E).PosSemidef) :
    E.trace.re ≤ 1 := by
  have h := hg.dotProduct_mulVec_nonneg (star f)
  have hv : vecProj (star f) *ᵥ star f = star f := by
    rw [vecProj,vecMulVec_mulVec,star_star,dotProduct_comm,hf]
    exact one_smul _ _
  change 0 ≤ star (star f) ⬝ᵥ (((1:Sq I) - E.trace • vecProj (star f)) *ᵥ star f) at h
  rw [star_star,sub_mulVec,one_mulVec,smul_mulVec,hv,dotProduct_sub,dotProduct_smul,
    dotProduct_comm f,hf,smul_eq_mul,mul_one] at h
  exact (Complex.le_def.mp (sub_nonneg.mp h)).1

def GramPin [Fintype T] (X : T → Sq I) (Y : T → Sq D) (f : I → ℂ) (y : D → ℂ)
    (E : Sq D) : Prop :=
  GramData X Y f y E ∧ E.PosSemidef ∧ E.trace.re ≤ 1 ∧
    ∃ F, Pin E F ∧ GramR Y y * F * E = GramR Y y ∧
      GramR Y y * F * (GramR Y y)ᴴ ≤ GramH X f * GramG f E * (GramH X f)ᴴ

theorem gram_pin_iff [Fintype T] (hf : star f ⬝ᵥ f = 1) :
    GramTest X Y f y E ↔ GramPin X Y f y E := by
  constructor
  · rintro ⟨hd,hg,h⟩
    have he : E.PosSemidef := h.submatrix Sum.inr
    obtain ⟨F,hF⟩ := pin_of_psd he
    exact ⟨hd,he,gram_trace_bound hf hg,F,hF,gram_schur_rev h hF⟩
  rintro ⟨hd,he,ht,F,hF,hr,hc⟩
  exact ⟨hd,gram_g_pos hf he ht,gram_schur he hF.psd hr hc⟩

end CatalyticStructure

namespace CatalyticStructure
open Matrix Finset QuantumCommon BlockDiagMemory QCert NoncommutingTargetRates SymmetricCondition
open scoped Kronecker MatrixOrder ComplexOrder Matrix.Norms.L2Operator
variable {T I D J : Type} [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D]
    [Fintype J] [DecidableEq J] {X : T → Sq I} {Y : T → Sq D}
    {f : I → ℂ} {y : D → ℂ} {E : Sq D}

theorem single_outer [Fintype T]
    (hx : ∀ i, IsQuantumState (X i)) (hY : ∀ i, IsQuantumState (Y i))
    (o : T) (hf : star f ⬝ᵥ f = 1) (hz : X o *ᵥ f = 0)
    (hy : star y ⬝ᵥ y = 1) (ho : Y o = vecProj y)
    (hs : ∀ i, LinearMap.range (X i).mulVecLin ≤
      LinearMap.range (X o).mulVecLin ⊔ Submodule.span ℂ ({f} : Set (I → ℂ))) :
    (CommonCatalytic X Y ↔ Exact X Y) ∧
    (Exact X Y ↔ ∃ E, GramLift X Y f y E) ∧
    (Exact X Y ↔ ∃ E, GramTest X Y f y E) ∧
    (Exact X Y ↔ ∃ E, GramPin X Y f y E) := by
  classical
  have hc := single_necessary hx hY o hf hz hy ho hs
  have he : (∃ E, GramTest X Y f y E) → Exact X Y := by
    rintro ⟨_,h⟩
    exact h.exact hf hy hx hY
  have ht : Exact X Y ↔ ∃ E, GramTest X Y f y E :=
    ⟨fun h => hc (ordinary_to_common h),he⟩
  refine ⟨⟨fun h => he (hc h),ordinary_to_common⟩,ht.trans ?_,ht,ht.trans ?_⟩
  · exact exists_congr fun _ => ⟨GramTest.lift,GramLift.test⟩
  exact exists_congr fun _ => gram_pin_iff hf

end CatalyticStructure
