import CatGram

namespace CatalyticStructure
open Matrix Finset QuantumCommon BlockDiagMemory QCert NoncommutingTargetRates SymmetricCondition
open scoped Kronecker MatrixOrder ComplexOrder Matrix.Norms.L2Operator
variable {T I D J : Type} [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D]
    [Fintype J] [DecidableEq J] {X : T → Sq I} {Y : T → Sq D}
    {f : I → ℂ} {y : D → ℂ} {E : Sq D}

scoped notation "GramChoi" => (fun {I D : Type} [DecidableEq I] [Fintype D]
    (f : I → ℂ) (y : D → ℂ) (W : Matrix I D ℂ) (E : Sq D) =>
  Matrix.of fun (u v : I × D) =>
    (GramG f E) (Prod.fst u) (Prod.fst v) * y (Prod.snd u) * star (y (Prod.snd v)) +
    y (Prod.snd u) * W (Prod.fst u) (Prod.snd v) * f (Prod.fst v) +
    star (f (Prod.fst u)) * star (W (Prod.fst v) (Prod.snd u)) * star (y (Prod.snd v)) +
    star (f (Prod.fst u)) * E (Prod.snd u) (Prod.snd v) * f (Prod.fst v))

omit [DecidableEq D] in
theorem gram_choi_psd {W : Matrix I D ℂ} (y : D → ℂ)
    (h : (fromBlocks (GramG f E) W Wᴴ E).PosSemidef) :
    (GramChoi f y W E).PosSemidef := by
  classical
  obtain ⟨A,B,ha,hb,he⟩ := gram_factor h
  let L := Matrix.of fun (u : I × D) (k : I ⊕ D) =>
    y u.2 * A u.1 k + star (f u.1) * B u.2 k
  have hm : GramChoi f y W E = L*Lᴴ := by
    ext ⟨a,i⟩ ⟨b,j⟩
    change GramG f E a b * y i * star (y j) + y i * W a j * f b +
      star (f a) * star (W b i) * star (y j) + star (f a) * E i j * f b = _
    rw [ha,hb,he]
    simp only [Matrix.mul_apply,conjTranspose_apply,L,of_apply,star_sum,
      Finset.sum_mul,Finset.mul_sum,← sum_add_distrib]
    refine sum_congr rfl fun k _ => ?_
    simp only [star_add,star_mul,star_star]
    ring
  rw [hm]
  exact posSemidef_self_mul_conjTranspose _

theorem gram_orth {W : Matrix I D ℂ} (hy : star y ⬝ᵥ y = 1)
    (h : (fromBlocks (GramG f E) W Wᴴ E).PosSemidef)
    (he : GramQ y * E = E) : W *ᵥ y = 0 := by
  classical
  obtain ⟨A,B,_,hw,hb⟩ := gram_factor h
  have hz : vecProj y * E = 0 := by
    change ((1:Sq D)-vecProj y)*E = E at he
    rwa [Matrix.sub_mul,Matrix.one_mul,sub_eq_self] at he
  have hz' : vecProj y * B = 0 := by
    apply Matrix.self_mul_conjTranspose_eq_zero.mp
    rw [conjTranspose_mul,← Matrix.mul_assoc,Matrix.mul_assoc _ B,← hb,hz,Matrix.zero_mul]
  have hv := congrArg Matrix.conjTranspose hz'
  rw [conjTranspose_mul,conjTranspose_zero] at hv
  have hp : (vecProj y)ᴴ *ᵥ y = y := by
    unfold vecProj
    rw [conjTranspose_vecMulVec,star_star,vecMulVec_mulVec,hy]
    exact one_smul _ _
  have hu : Bᴴ *ᵥ y = 0 := by
    calc
      _ = Bᴴ *ᵥ (vecProj y)ᴴ *ᵥ y := by rw [hp]
      _ = _ := by rw [Matrix.mulVec_mulVec,hv,Matrix.zero_mulVec]
  rw [hw,← Matrix.mulVec_mulVec,hu,Matrix.mulVec_zero]

omit [DecidableEq D] in
theorem gram_choi_trace {W : Matrix I D ℂ} (f : I → ℂ) (E : Sq D)
    (hy : star y ⬝ᵥ y = 1) (hw : W *ᵥ y = 0) :
    ∀ A, trace (linearOfChoi (GramChoi f y W E) A) = trace A := by
  rw [choi_trace_iff]
  intro a b
  calc
    _ = GramG f E a b * (star y ⬝ᵥ y) + (W *ᵥ y) a * f b +
        star (f a) * star ((W *ᵥ y) b) + star (f a) * E.trace * f b := by
      simp only [of_apply,dotProduct,Pi.star_apply,Matrix.mulVec,trace,diag_apply,star_sum,
        Finset.mul_sum,Finset.sum_mul,← sum_add_distrib]
      refine sum_congr rfl fun j _ => ?_
      rw [star_mul]
      ring
    _ = _ := by
      rw [hy,hw]
      simp only [vecProj,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,
        vecMulVec_apply,Pi.star_apply,Pi.zero_apply,star_zero,star_star,Matrix.one_apply]
      ring

theorem gram_channel {W : Matrix I D ℂ} (hy : star y ⬝ᵥ y = 1)
    (h : (fromBlocks (GramG f E) W Wᴴ E).PosSemidef) (he : GramQ y * E = E) :
    ∃ M : CPTPMap I D, ∀ A, M.apply A = linearOfChoi (GramChoi f y W E) A := by
  apply (channel_iff_kraus _).mp
  rw [channel_iff_choi,choi_of_linearOfChoi]
  exact ⟨gram_choi_trace f E hy (gram_orth hy h he),gram_choi_psd y h⟩

end CatalyticStructure

namespace CatalyticStructure
open Matrix Finset QuantumCommon BlockDiagMemory QCert NoncommutingTargetRates SymmetricCondition
open scoped Kronecker MatrixOrder ComplexOrder Matrix.Norms.L2Operator
variable {T I D J : Type} [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D]
    [Fintype J] [DecidableEq J] {X : T → Sq I} {Y : T → Sq D}
    {f : I → ℂ} {y : D → ℂ} {E : Sq D}

omit [DecidableEq I] [Fintype D] [DecidableEq D] in
theorem gram_cross_sum (A : Sq I) (W : Matrix I D ℂ) (f : I → ℂ) (y : D → ℂ)
    (i j : D) : (∑ a, ∑ b, A a b * (y i * W a j * f b)) =
      vecMulVec y ((A *ᵥ f) ᵥ* W) i j := by
  simp only [vecMulVec_apply,Matrix.mulVec,Matrix.vecMul,dotProduct,Finset.mul_sum,Finset.sum_mul]
  exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => by ring

omit [DecidableEq I] [Fintype D] [DecidableEq D] in
theorem gram_star_sum {A : Sq I} (ha : A.IsHermitian) (W : Matrix I D ℂ) (f : I → ℂ)
    (y : D → ℂ) (i j : D) :
    (∑ a, ∑ b, A a b * (star (f a) * star (W b i) * star (y j))) =
      (vecMulVec y ((A *ᵥ f) ᵥ* W))ᴴ i j := by
  rw [conjTranspose_apply,← gram_cross_sum,sum_comm]
  simp only [star_sum]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  have hh : star (A a b) = A b a := congrArg (fun M : Sq I => M b a) ha.eq
  simp only [star_mul,hh]
  ring

omit [DecidableEq I] [DecidableEq D] [Fintype D] in
theorem gram_outer_sum (A : Sq I) (f : I → ℂ) (E : Sq D) (i j : D) :
    (∑ a, ∑ b, A a b * (star (f a) * E i j * f b)) =
      (GramP f A • E) i j := by
  simp only [Matrix.mulVec,dotProduct,Pi.star_apply,Finset.mul_sum,Finset.sum_mul,
    Matrix.smul_apply,smul_eq_mul]
  exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => by ring

omit [DecidableEq D] in
theorem gram_head_sum (A : Sq I) (f : I → ℂ) (E : Sq D) :
    (∑ a, ∑ b, A a b * GramG f E a b) = A.trace - GramP f A * E.trace := by
  simp only [vecProj,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,vecMulVec_apply,
    Pi.star_apply,star_star,mul_sub,sum_sub_distrib,Matrix.one_apply,mul_ite,mul_one,mul_zero,
    sum_ite_eq,mem_univ,ite_true]
  congr 1
  simp only [Matrix.mulVec,dotProduct,Pi.star_apply,Finset.mul_sum,Finset.sum_mul]
  exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => by ring

omit [DecidableEq D] in
theorem gram_choi_apply {A : Sq I} (ha : A.IsHermitian) (f : I → ℂ) (y : D → ℂ)
    (W : Matrix I D ℂ) (E : Sq D) :
    let K := vecMulVec y ((A *ᵥ f) ᵥ* W)
    linearOfChoi (GramChoi f y W E) A =
      (A.trace - GramP f A * E.trace) • vecProj y + K + Kᴴ + GramP f A • E := by
  intro K
  ext i j
  change (∑ a, ∑ b, A a b * GramChoi f y W E (a,i) (b,j)) = _
  simp only [of_apply,mul_add,sum_add_distrib,Matrix.add_apply]
  rw [gram_cross_sum A W f y i j,gram_star_sum ha W f y i j,gram_outer_sum A f E i j]
  have hh : (∑ a, ∑ b, A a b * (GramG f E a b * y i * star (y j))) =
      ((A.trace - GramP f A * E.trace) • vecProj y) i j := by
    rw [← gram_head_sum A f E]
    simp only [Matrix.smul_apply,vecProj,vecMulVec_apply,smul_eq_mul,Pi.star_apply,
      Finset.sum_mul,mul_assoc]
  rw [hh]

end CatalyticStructure

namespace CatalyticStructure
open Matrix Finset QuantumCommon BlockDiagMemory QCert NoncommutingTargetRates SymmetricCondition
open scoped Kronecker MatrixOrder ComplexOrder Matrix.Norms.L2Operator
variable {T I D J : Type} [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D]
    [Fintype J] [DecidableEq J] {X : T → Sq I} {Y : T → Sq D}
    {f : I → ℂ} {y : D → ℂ} {E : Sq D}

theorem gram_rebuild (hy : star y ⬝ᵥ y = 1) {A : Sq D} (ha : A.IsHermitian) :
    let K := vecMulVec y (star y ᵥ* (A * GramQ y))
    A = (A.trace - trace (GramQ y * A * GramQ y)) • vecProj y +
      K + Kᴴ + GramQ y * A * GramQ y := by
  intro K
  have he : A.trace - trace (GramQ y * A * GramQ y) = trace (vecProj y * A) :=
    sub_eq_iff_eq_add.mpr (gram_trace_split hy _)
  have hk : K = vecProj y * A * GramQ y := by
    rw [Matrix.mul_assoc,vecProj,vecMulVec_mul]
  have hh : trace (vecProj y * A) • vecProj y = vecProj y * A * vecProj y := by
    unfold vecProj
    rw [vecMulVec_mul,vecMulVec_mul_vecMulVec,trace_vecMulVec,dotProduct_comm,
      vecMulVec_smul]
  have hv : (vecProj y)ᴴ = vecProj y := by rw [vecProj,conjTranspose_vecMulVec,star_star]
  rw [he,hh,hk,conjTranspose_mul,conjTranspose_mul,ha.eq,hv,gram_q_adj,
    ← Matrix.mul_assoc,← Matrix.mul_add,add_assoc,← Matrix.mul_add]
  have hq : vecProj y + GramQ y = 1 := add_sub_cancel _ _
  rw [hq,Matrix.mul_one,Matrix.mul_one,← Matrix.add_mul,hq,Matrix.one_mul]

theorem GramLift.exact (h : GramLift X Y f y E) (_hf : star f ⬝ᵥ f = 1)
    (hy : star y ⬝ᵥ y = 1) (hx : ∀ i, IsQuantumState (X i)) (hY : ∀ i, IsQuantumState (Y i)) :
    Exact X Y := by
  obtain ⟨hd,W,hw,hb⟩ := h
  obtain ⟨M,hm⟩ := gram_channel hy hb hd.1
  refine ⟨M,fun i => ?_⟩
  have he : ((X i *ᵥ f) ᵥ* W) = star y ᵥ* (Y i * GramQ y) :=
    congrArg (fun A : Matrix T D ℂ => A i) hw
  have hh := gram_rebuild hy (hY i).1.isHermitian
  rw [hd.2,trace_smul,smul_eq_mul,(hY i).2] at hh
  rw [hm,gram_choi_apply (hx i).1.isHermitian,(hx i).2,he]
  exact hh.symm

theorem GramTest.exact [Fintype T] (h : GramTest X Y f y E) (hf : star f ⬝ᵥ f = 1)
    (hy : star y ⬝ᵥ y = 1) (hx : ∀ i, IsQuantumState (X i)) (hY : ∀ i, IsQuantumState (Y i)) :
    Exact X Y :=
  h.lift.exact hf hy hx hY

end CatalyticStructure
