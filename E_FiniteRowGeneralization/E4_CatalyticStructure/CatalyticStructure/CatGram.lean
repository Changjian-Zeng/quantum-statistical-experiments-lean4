import NoncommutingTargetRates

namespace CatalyticStructure
open Matrix Finset QuantumCommon BlockDiagMemory QCert NoncommutingTargetRates SymmetricCondition
open scoped Kronecker MatrixOrder ComplexOrder Matrix.Norms.L2Operator
variable {T I D J : Type} [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D]
    [Fintype J] [DecidableEq J] {X : T → Sq I} {Y : T → Sq D}
    {f : I → ℂ} {y : D → ℂ} {E : Sq D}

scoped notation "GramQ" => (fun {D : Type} [DecidableEq D] (y : D → ℂ) =>
  (1 : Sq D) - vecProj y)

scoped notation "GramP" => (fun {I : Type} [Fintype I] (f : I → ℂ) (A : Sq I) =>
  star f ⬝ᵥ (A *ᵥ f))

scoped notation "GramG" => (fun {I D : Type} [DecidableEq I] [Fintype D] (f : I → ℂ) (E : Sq D) =>
  (1 : Sq I) - Matrix.trace E • vecProj (star f))

scoped notation "GramH" => (fun {T I : Type} [Fintype I] (X : T → Sq I) (f : I → ℂ) =>
  Matrix.of fun i => X i *ᵥ f)

scoped notation "GramR" => (fun {T D : Type} [Fintype D] [DecidableEq D]
    (Y : T → Sq D) (y : D → ℂ) => Matrix.of fun i => star y ᵥ* (Y i * GramQ y))

def GramData (X : T → Sq I) (Y : T → Sq D) (f : I → ℂ) (y : D → ℂ) (E : Sq D) : Prop :=
  GramQ y * E = E ∧ ∀ i, GramQ y * Y i * GramQ y = GramP f (X i) • E

def GramLift (X : T → Sq I) (Y : T → Sq D) (f : I → ℂ) (y : D → ℂ) (E : Sq D) : Prop :=
  GramData X Y f y E ∧ ∃ W : Matrix I D ℂ,
    GramH X f * W = GramR Y y ∧ (fromBlocks (GramG f E) W Wᴴ E).PosSemidef

def GramTest (X : T → Sq I) (Y : T → Sq D) (f : I → ℂ) (y : D → ℂ) (E : Sq D) : Prop :=
  GramData X Y f y E ∧ (GramG f E).PosSemidef ∧
    (fromBlocks (GramH X f * GramG f E * (GramH X f)ᴴ)
      (GramR Y y) (GramR Y y)ᴴ E).PosSemidef

end CatalyticStructure

namespace CatalyticStructure
open Matrix Finset QuantumCommon BlockDiagMemory QCert NoncommutingTargetRates SymmetricCondition
open scoped Kronecker MatrixOrder ComplexOrder Matrix.Norms.L2Operator
variable {T I D J : Type} [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D]
    [Fintype J] [DecidableEq J] {X : T → Sq I} {Y : T → Sq D}
    {f : I → ℂ} {y : D → ℂ} {E : Sq D}

omit [DecidableEq I] in
theorem gram_root {G : Sq I} (hg : G.PosSemidef) :
    ∃ A : Sq I, G = A * Aᴴ := by
  classical
  let A := CFC.sqrt G
  have ha : A.IsHermitian := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)).isHermitian
  refine ⟨A,?_⟩
  rw [ha.eq]
  exact (CFC.sqrt_mul_sqrt_self G hg.nonneg).symm

omit [DecidableEq I] [DecidableEq D] in
theorem gram_factor {G : Sq I} {W : Matrix I D ℂ}
    (h : (fromBlocks G W Wᴴ E).PosSemidef) :
    ∃ (A : Matrix I (I ⊕ D) ℂ) (B : Matrix D (I ⊕ D) ℂ),
      G = A*Aᴴ ∧ W = A*Bᴴ ∧ E = B*Bᴴ := by
  obtain ⟨M,hm⟩ := gram_root h
  refine ⟨M.submatrix Sum.inl id,M.submatrix Sum.inr id,?_,?_,?_⟩
  · rw [conjTranspose_submatrix,← Matrix.submatrix_mul _ _ _ _ _ Function.bijective_id,← hm]
    rfl
  · rw [conjTranspose_submatrix,← Matrix.submatrix_mul _ _ _ _ _ Function.bijective_id,← hm]
    rfl
  rw [conjTranspose_submatrix,← Matrix.submatrix_mul _ _ _ _ _ Function.bijective_id,← hm]
  rfl

omit [Fintype I] [Fintype D] [DecidableEq I] [DecidableEq D] [DecidableEq J] in
theorem gram_join (A : Matrix I J ℂ) (B : Matrix D J ℂ) :
    (fromBlocks (A*Aᴴ) (A*Bᴴ) (A*Bᴴ)ᴴ (B*Bᴴ)).PosSemidef := by
  have h := posSemidef_self_mul_conjTranspose (fromRows A B)
  have he : (fromRows A B)ᴴ = fromCols Aᴴ Bᴴ := by ext x (y | y) <;> rfl
  rw [he,fromRows_mul_fromCols] at h
  rwa [conjTranspose_mul,conjTranspose_conjTranspose]

omit [Fintype D] [DecidableEq I] [DecidableEq D] in
theorem gram_pad {G L : Sq I} {W : Matrix I D ℂ}
    (h : (fromBlocks L W Wᴴ E).PosSemidef) (hl : (G-L).PosSemidef) :
    (fromBlocks G W Wᴴ E).PosSemidef := by
  obtain ⟨A,ha⟩ := gram_root hl
  have hp := gram_join A (0:Matrix D I ℂ)
  rw [← ha] at hp
  have hh := hp.add h
  simpa only [fromBlocks_add,conjTranspose_zero,Matrix.mul_zero,sub_add_cancel,zero_add] using hh

omit [DecidableEq I] [DecidableEq D] in
theorem gram_compress [Fintype T] {G : Sq I} {W : Matrix I D ℂ}
    (h : (fromBlocks G W Wᴴ E).PosSemidef) (H : Matrix T I ℂ) :
    (fromBlocks (H*G*Hᴴ) (H*W) (H*W)ᴴ E).PosSemidef := by
  obtain ⟨A,B,rfl,rfl,rfl⟩ := gram_factor h
  simpa only [conjTranspose_mul,conjTranspose_conjTranspose,Matrix.mul_assoc] using gram_join (H*A) B

end CatalyticStructure

namespace CatalyticStructure
open Matrix Finset QuantumCommon BlockDiagMemory QCert NoncommutingTargetRates SymmetricCondition
open scoped Kronecker MatrixOrder ComplexOrder Matrix.Norms.L2Operator
variable {T I D J : Type} [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D]
    [Fintype J] [DecidableEq J] {X : T → Sq I} {Y : T → Sq D}
    {f : I → ℂ} {y : D → ℂ} {E : Sq D}

omit [DecidableEq I] in
theorem gram_source_trace (hf : star f ⬝ᵥ f = 1) (A B : Sq I) :
    trace (A * vecProj f * (B * vecProj f)ᴴ) = (A *ᵥ f) ⬝ᵥ star (B *ᵥ f) := by
  unfold vecProj
  rw [mul_vecMulVec,mul_vecMulVec,conjTranspose_vecMulVec,star_star,vecMulVec_mul_vecMulVec,
    hf,one_smul,trace_vecMulVec]

omit [Fintype D] in
theorem gram_q_adj (y : D → ℂ) : (GramQ y)ᴴ = GramQ y := by
  dsimp only [vecProj]
  rw [conjTranspose_sub,conjTranspose_one,conjTranspose_vecMulVec,star_star]

theorem gram_q_idem (hy : star y ⬝ᵥ y = 1) : GramQ y * GramQ y = GramQ y := by
  dsimp only [vecProj]
  rw [Matrix.sub_mul,Matrix.one_mul,Matrix.mul_sub,Matrix.mul_one,vecMulVec_mul_vecMulVec,
    hy,one_smul,sub_self,sub_zero]

theorem gram_trace_split (hy : star y ⬝ᵥ y = 1) (A : Sq D) :
    trace A = trace (vecProj y * A) + trace (GramQ y * A * GramQ y) := by
  rw [trace_mul_cycle,gram_q_idem hy,← trace_add,← Matrix.add_mul]
  dsimp only
  rw [add_sub_cancel,Matrix.one_mul]

theorem gram_cross_trace (hy : star y ⬝ᵥ y = 1) (A B F : Sq D)
    (he : E.PosSemidef) (hfe : E * F * E = E) (p q : ℂ)
    (ha : GramQ y * A = p • E) (hb : GramQ y * B = q • E) :
    trace (A * F * Bᴴ) =
      (star y ᵥ* A ᵥ* F) ⬝ᵥ star (star y ᵥ* B) + (p*star q)*E.trace := by
  rw [gram_trace_split hy]
  congr 1
  · unfold vecProj
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc,vecMulVec_mul,vecMulVec_mul,vecMulVec_mul,
      trace_vecMulVec,dotProduct_comm,← dotProduct_mulVec,Matrix.star_vecMul,star_star]
  have hb' := congrArg Matrix.conjTranspose hb
  rw [conjTranspose_mul,gram_q_adj,conjTranspose_smul,he.isHermitian.eq] at hb'
  rw [← Matrix.mul_assoc _ _ Bᴴ,← Matrix.mul_assoc _ A,ha,Matrix.mul_assoc _ Bᴴ,hb',
    Matrix.smul_mul,Matrix.smul_mul,Matrix.mul_smul,hfe,smul_smul,trace_smul,smul_eq_mul]

omit [DecidableEq I] [DecidableEq D] in
theorem gram_eval (H : Matrix T I ℂ) (M : Matrix I D ℂ) (R : Matrix T D ℂ) (i j : T) :
    (H * M * Rᴴ) i j = (H i ᵥ* M) ⬝ᵥ star (R j) := rfl

end CatalyticStructure

namespace CatalyticStructure
open Matrix Finset QuantumCommon BlockDiagMemory QCert NoncommutingTargetRates SymmetricCondition
open scoped Kronecker MatrixOrder ComplexOrder Matrix.Norms.L2Operator
variable {T I D J : Type} [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D]
    [Fintype J] [DecidableEq J] {X : T → Sq I} {Y : T → Sq D}
    {f : I → ℂ} {y : D → ℂ} {E : Sq D}

omit [DecidableEq D] in
theorem gram_g_eval (X : T → Sq I) (f : I → ℂ) (E : Sq D) (i j : T) :
    (GramH X f * GramG f E * (GramH X f)ᴴ) i j =
      (X i *ᵥ f) ⬝ᵥ star (X j *ᵥ f) -
        (GramP f (X i) * star (GramP f (X j))) * E.trace := by
  let H := GramH X f
  have hp (i : T) : (H *ᵥ star f) i = GramP f (X i) := dotProduct_comm _ _
  have he : H * vecProj (star f) * Hᴴ = vecProj (H *ᵥ star f) := by
    unfold vecProj
    rw [mul_vecMulVec,vecMulVec_mul,← Matrix.star_mulVec]
  change (H * ((1:Sq I) - E.trace • vecProj (star f)) * Hᴴ) i j = _
  rw [Matrix.mul_sub,Matrix.mul_one,Matrix.sub_mul,Matrix.mul_smul,Matrix.smul_mul,he,
    Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,mul_comm E.trace]
  change _ - ((H *ᵥ star f) i * star ((H *ᵥ star f) j)) * E.trace = _
  rw [hp,hp]
  rfl

omit [DecidableEq D] in
theorem gram_g_pos (hf : star f ⬝ᵥ f = 1) (hE : E.PosSemidef) (ht : E.trace.re ≤ 1) :
    (GramG f E).PosSemidef := by
  apply psd_le_one_of_trace_re_le_one ((vecProj_posSemidef _).smul hE.trace_nonneg)
  rw [trace_smul,vecProj,trace_vecMulVec,star_star,hf,smul_eq_mul,mul_one]
  exact ht

omit [DecidableEq D] [DecidableEq I] in
theorem gram_schur {G : Sq I} {R : Matrix I D ℂ} {F : Sq D}
    (hE : E.PosSemidef) (hF : F.PosSemidef) (hr : R*F*E = R)
    (hc : R*F*Rᴴ ≤ G) : (fromBlocks G R Rᴴ E).PosSemidef := by
  classical
  have hh := hE.mul_mul_conjTranspose_same (fromRows (R*F) (1:Sq D))
  have hu : (fromRows (R*F) (1:Sq D))ᴴ = fromCols (R*F)ᴴ (1:Sq D) := by
    ext i (j|j)
    · rfl
    · exact congrArg (fun M : Sq D => M i j) conjTranspose_one
  have hv : E*F*Rᴴ = Rᴴ := by
    have he := congrArg Matrix.conjTranspose hr
    rwa [conjTranspose_mul,conjTranspose_mul,hE.isHermitian.eq,hF.isHermitian.eq,
      ← Matrix.mul_assoc] at he
  rw [hu,fromRows_mul,fromRows_mul_fromCols,hr,Matrix.one_mul,Matrix.mul_one,Matrix.mul_one,
    conjTranspose_mul,hF.isHermitian.eq,← Matrix.mul_assoc R,← Matrix.mul_assoc E,hv] at hh
  exact gram_pad hh (Matrix.le_iff.mp hc)

theorem gram_compare [Fintype T] {F : Sq D} (hf : star f ⬝ᵥ f = 1) (hy : star y ⬝ᵥ y = 1)
    (hD : E.PosSemidef) (ht : E.trace.re ≤ 1) (hd : GramData X Y f y E)
    (hF : F.PosSemidef) (hfe : E * F * E = E)
    (hr : ∀ i, Y i * GramQ y * F * E = Y i * GramQ y)
    (hcmp : (Matrix.of fun i j => trace (Y i * GramQ y * F * (Y j * GramQ y)ᴴ)) ≤
      (Matrix.of fun i j => trace (X i * vecProj f * (X j * vecProj f)ᴴ))) :
    GramTest X Y f y E := by
  classical
  have hh : GramR Y y * F * E = GramR Y y := by
    ext i j
    change ((star y ᵥ* (Y i * GramQ y)) ᵥ* F ᵥ* E) j = (star y ᵥ* (Y i * GramQ y)) j
    rw [Matrix.vecMul_vecMul,Matrix.vecMul_vecMul,← Matrix.mul_assoc,hr]
  refine ⟨hd,gram_g_pos hf hD ht,gram_schur hD hF hh ?_⟩
  rw [Matrix.le_iff] at hcmp ⊢
  refine Eq.mp (congrArg Matrix.PosSemidef ?_) hcmp
  ext i j
  have hu (i : T) : GramQ y * (Y i * GramQ y) = GramP f (X i) • E := by
    rw [← Matrix.mul_assoc,hd.2]
  rw [Matrix.sub_apply,Matrix.sub_apply,of_apply,of_apply,gram_source_trace hf,
    gram_cross_trace hy _ _ _ hD hfe _ _ (hu i) (hu j),gram_g_eval,gram_eval]
  rw [← sub_sub,sub_right_comm]
  rfl

end CatalyticStructure

namespace CatalyticStructure
open Matrix Finset QuantumCommon BlockDiagMemory QCert NoncommutingTargetRates SymmetricCondition
open scoped Kronecker MatrixOrder ComplexOrder Matrix.Norms.L2Operator
variable {T I D J : Type} [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D]
    [Fintype J] [DecidableEq J] {X : T → Sq I} {Y : T → Sq D}
    {f : I → ℂ} {y : D → ℂ} {E : Sq D}

omit [DecidableEq I] [DecidableEq D] in
theorem gram_retract (H : Matrix D I ℂ) :
    ∃ M : Matrix I D ℂ, (M*H)ᴴ = M*H ∧ (M*H)*(M*H) = M*H ∧ H*(M*H) = H := by
  classical
  let P := Ortho (LinearMap.range Hᴴ.mulVecLin)
  obtain ⟨ha,hp,hr⟩ := ortho_spec (LinearMap.range Hᴴ.mulVecLin)
  have hz (i : I) : ∃ x, Hᴴ *ᵥ x = P.col i := by
    rw [← Matrix.mulVec_single_one]
    exact hr.le ⟨Pi.single i 1,rfl⟩
  choose x hx using hz
  let N : Matrix D I ℂ := Matrix.of fun j i => x i j
  have he : Hᴴ * N = P := Matrix.ext fun i j => congrFun (hx j) i
  have hh : Nᴴ * H = P := by
    have ht := congrArg Matrix.conjTranspose he
    rwa [conjTranspose_mul,conjTranspose_conjTranspose,ha] at ht
  have hfix := SupportCompletion.fix_mul P hp Hᴴ hr.ge
  have hfix' := congrArg Matrix.conjTranspose hfix
  rw [conjTranspose_mul,conjTranspose_conjTranspose,ha] at hfix'
  exact ⟨Nᴴ,by rw [hh]; exact ⟨ha,hp,hfix'⟩⟩

omit [DecidableEq I] [DecidableEq D] [DecidableEq J] in
theorem gram_same {A : Matrix D J ℂ} {B : Matrix D I ℂ} (he : A*Aᴴ = B*Bᴴ)
    (M : Sq D) (hm : M*B = B) : M*A = A := by
  classical
  have hz : (M-1)*B = 0 := by rw [Matrix.sub_mul,hm,Matrix.one_mul,sub_self]
  have hx : (M-1)*A = 0 := by
    apply Matrix.self_mul_conjTranspose_eq_zero.mp
    rw [conjTranspose_mul,← Matrix.mul_assoc,Matrix.mul_assoc _ A,he,
      ← Matrix.mul_assoc _ B,hz,Matrix.zero_mul,Matrix.zero_mul]
  rwa [Matrix.sub_mul,Matrix.one_mul,sub_eq_zero] at hx

omit [DecidableEq I] [DecidableEq D] [DecidableEq J] in
theorem gram_contract {H : Matrix D I ℂ} {G : Sq I} {A : Matrix D J ℂ}
    (hg : G.PosSemidef) (he : H*G*Hᴴ = A*Aᴴ) :
    ∃ C : Matrix I J ℂ, H*C = A ∧ (G-C*Cᴴ).PosSemidef := by
  classical
  obtain ⟨L,rfl⟩ := gram_root hg
  let B := H*L
  have ha : A*Aᴴ = B*Bᴴ := by
    unfold B
    rw [← he,conjTranspose_mul]
    simp only [Matrix.mul_assoc]
  obtain ⟨M,hs,hp,hb⟩ := gram_retract B
  have hma := gram_same ha (B*M) (by rw [Matrix.mul_assoc,hb])
  have h₁ : M * (A*Aᴴ) * Mᴴ = M*B := by
    rw [ha,← Matrix.mul_assoc,Matrix.mul_assoc _ Bᴴ,← conjTranspose_mul,hs,hp]
  refine ⟨L*(M*A),?_,?_⟩
  · exact (Matrix.mul_assoc H L (M*A)).symm.trans
      ((Matrix.mul_assoc B M A).symm.trans hma)
  have hz : ((1:Sq I)-M*B).PosSemidef := by
    have hh := posSemidef_self_mul_conjTranspose ((1:Sq I)-M*B)
    rwa [conjTranspose_sub,conjTranspose_one,hs,Matrix.sub_mul,Matrix.one_mul,
      Matrix.mul_sub,Matrix.mul_one,hp,sub_self,sub_zero] at hh
  have ht : M*A*(M*A)ᴴ = M*B := by
    rw [conjTranspose_mul,← Matrix.mul_assoc,Matrix.mul_assoc _ A,h₁]
  have hh := hz.mul_mul_conjTranspose_same L
  rw [conjTranspose_mul,← Matrix.mul_assoc,Matrix.mul_assoc _ (M*A),ht]
  rwa [Matrix.mul_sub,Matrix.mul_one,Matrix.sub_mul] at hh

theorem GramTest.lift [Fintype T] (h : GramTest X Y f y E) : GramLift X Y f y E := by
  obtain ⟨hd,hg,h⟩ := h
  obtain ⟨A,B,ha,hb,he⟩ := gram_factor h
  obtain ⟨C,hc,hc'⟩ := gram_contract hg ha
  refine ⟨hd,C*Bᴴ,?_,?_⟩
  · rw [← Matrix.mul_assoc,hc,hb]
  have hh := gram_pad (gram_join C B) hc'
  rwa [← he] at hh

theorem GramLift.test [Fintype T] (h : GramLift X Y f y E) : GramTest X Y f y E := by
  obtain ⟨hd,W,hw,h⟩ := h
  refine ⟨hd,h.submatrix Sum.inl,?_⟩
  rw [← hw]
  exact gram_compress h _

end CatalyticStructure
