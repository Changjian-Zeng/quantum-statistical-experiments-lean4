import CatColumns
import CatSupport
import CatOrder
import CatRates
import CatPowers

namespace CatalyticStructure
open Matrix QuantumCommon BlockDiagMemory QCert NoncommutingTargetRates SymmetricCondition
open scoped MatrixOrder ComplexOrder Kronecker
variable {I D G T S : Type} [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D]
  [Fintype G] [DecidableEq G] {A B P : Sq I} {E F Q : Sq D} {J M K N : Sq G}
  {X : T → Sq I} {Y : T → Sq D}
variable {W C Z ρ : Sq G} {p : T → ℝ} {U : CPTPMap (I × G) (D × G)}
  {H : T → Sq G}

theorem Physical.change {L : T → Sq I} {R : T → Sq D}
    (a : Physical U K J A Q L R) (hl : ∀ i, L i * B * A = L i)
    (hm : M * J = K * J) (i : T) :
    U.apply (L i ⊗ₖ M) * (Q ⊗ₖ J) = R i ⊗ₖ (M * J) := by
  rw [hm,← a.col]
  simp only [CPTPMap.apply,CPMap.apply,Matrix.sum_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hz : (M-K)*J = 0 := by rw [Matrix.sub_mul,hm,sub_self]
  have h := congrArg (fun z => ((L i * B) ⊗ₖ (1 : Sq G)) * z) (a.wipe _ hz k)
  rw [← Matrix.mul_assoc,← Matrix.mul_assoc,← mul_kronecker_mul,hl,Matrix.one_mul,
    show (L i ⊗ₖ (M-K)) = L i ⊗ₖ M - L i ⊗ₖ K by
      ext; simp [kroneckerMap_apply,mul_sub],Matrix.sub_mul,Matrix.sub_mul,Matrix.mul_zero,sub_eq_zero] at h
  simpa only [Matrix.mul_assoc] using congrArg (fun z => U.kraus k * z) h

theorem clip_insert {o : T} (hx : (X o).PosSemidef)
    (hp : Anchor.KernelProj (X o) P) (hq : Anchor.KernelProj (Y o) Q)
    (hk : K.PosDef) (hu : U.apply (X o ⊗ₖ K) = Y o ⊗ₖ K)
    (L : Sq I) (M J : Sq G) :
    (Q ⊗ₖ J) * U.apply ((P * L) ⊗ₖ M) = (Q ⊗ₖ J) * U.apply (L ⊗ₖ M) := by
  have h := Anchor.anchorKill (V := U.kraus) hp hq (fun _ => rfl) hx hk hu
  simp only [CPTPMap.apply,CPMap.apply,Matrix.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  have he := congrArg Matrix.conjTranspose (h k)
  rw [conjTranspose_mul,conjTranspose_mul,conjTranspose_kronecker,conjTranspose_kronecker,
    conjTranspose_one,hp.1.eq,hq.1.eq,conjTranspose_conjTranspose] at he
  have hw : (Q ⊗ₖ J) * U.kraus k * (P ⊗ₖ (1 : Sq G)) = (Q ⊗ₖ J) * U.kraus k := by
    simpa only [← Matrix.mul_assoc,← mul_kronecker_mul,Matrix.one_mul,Matrix.mul_one]
      using congrArg (fun z => ((1 : Sq D) ⊗ₖ J) * z) he
  have h' : (P * L) ⊗ₖ M = (P ⊗ₖ (1 : Sq G)) * (L ⊗ₖ M) := by
    rw [← mul_kronecker_mul,Matrix.one_mul]
  rw [h']
  simp only [← Matrix.mul_assoc,hw]

end CatalyticStructure

namespace CatalyticStructure
open Matrix QuantumCommon BlockDiagMemory QCert NoncommutingTargetRates SymmetricCondition
open scoped MatrixOrder ComplexOrder Kronecker
variable {I D G T S : Type} [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D]
  [Fintype G] [DecidableEq G] {A B P : Sq I} {E F Q : Sq D} {J M K N : Sq G}
  {X : T → Sq I} {Y : T → Sq D}
variable {W C Z ρ : Sq G} {p : T → ℝ} {U : CPTPMap (I × G) (D × G)}
  {H : T → Sq G}

theorem Physical.bottom {o : T} {p : ℝ} {L : S → Sq I} {R : S → Sq D}
    (a : Physical U K J A Q L R) (hl : ∀ i, L i * B * A = L i)
    (hm : M * J = K * J)
    (hx : (X o).PosSemidef)
    (hp : Anchor.KernelProj (X o) P) (hq : Anchor.KernelProj (Y o) Q)
    (hk : (H o).PosDef) (hu : U.apply (X o ⊗ₖ H o) = Y o ⊗ₖ H o)
    (i : S) (hr : 0 < p) (hg : P * L i = p • A) (he : Q * R i = p • E) :
    (Q ⊗ₖ J) * U.apply (A ⊗ₖ M) * (Q ⊗ₖ J) = E ⊗ₖ (J*M*J) := by
  have h := congrArg (fun Z => (Q ⊗ₖ J) * Z) (a.change hl hm i)
  rw [← Matrix.mul_assoc,← clip_insert hx hp hq hk hu,← mul_kronecker_mul,hg,he,
    ← Matrix.mul_assoc J] at h
  apply smul_right_injective _ hr.ne'
  simpa only [smul_kronecker,CPTPMap.apply,CPMap.apply,Matrix.mul_smul,Matrix.smul_mul,
    ← Finset.smul_sum] using h

omit [DecidableEq G] in
theorem short_normal (hm : M.PosSemidef) (hn : N.IsHermitian) (hp : M ≠ 0)
    (h : M * J * N * J * M = M) :
    ∃ c : ℝ, IsQuantumState (c • M) ∧ (c⁻¹ • N).IsHermitian ∧
      (c • M) * J * (c⁻¹ • N) * J * (c • M) = c • M := by
  have htr := (Complex.nonneg_iff.mp hm.trace_nonneg)
  have hh : (M.trace.re : ℂ) = M.trace := Complex.ext rfl htr.2
  have ht : 0 < M.trace.re := htr.1.lt_of_ne fun e => hp (hm.trace_eq_zero_iff.mp
    (by rw [← hh,← e,Complex.ofReal_zero]))
  refine ⟨(M.trace.re)⁻¹,⟨hm.smul (inv_nonneg.mpr ht.le),?_⟩,?_,?_⟩
  · rw [trace_smul,Complex.real_smul,Complex.ofReal_inv,hh,inv_mul_cancel₀]
    exact fun he => hp (hm.trace_eq_zero_iff.mp he)
  · simp only [IsHermitian,conjTranspose_smul,star_trivial,hn.eq]
  · simp only [Matrix.smul_mul,Matrix.mul_smul,inv_inv,h,smul_inv_smul₀ ht.ne']

end CatalyticStructure

namespace CatalyticStructure
open Matrix QuantumCommon BlockDiagMemory QCert NoncommutingTargetRates SymmetricCondition
open scoped MatrixOrder ComplexOrder Kronecker
variable {I D G T S : Type} [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D]
  [Fintype G] [DecidableEq G] {A B P : Sq I} {E F Q : Sq D} {J M K N : Sq G}
  {X : T → Sq I} {Y : T → Sq D}
variable {W C Z ρ : Sq G} {p : T → ℝ} {U : CPTPMap (I × G) (D × G)}
  {H : T → Sq G}

def Comparison (X : T → Sq I) (Y : T → Sq D)
    (L : S → Sq I) (R : S → Sq D) (B : Sq I) (F : Sq D) : Prop :=
  ∃ W : CPTPMap I D, (∀ i, LinearMap.range (W.apply (X i)).mulVecLin ≤
      LinearMap.range (Y i).mulVecLin) ∧
    OrderGrid (fun i j => R i * F * (R j)ᴴ) ≤
      OrderGrid (fun i j => W.apply (L i * B * (L j)ᴴ)) ∧
    (Matrix.of fun i j => trace (R i * F * (R j)ᴴ)) ≤
      (Matrix.of fun i j => trace (L i * B * (L j)ᴴ))

theorem order_complete {L : S → Sq I} {R : S → Sq D}
    (hx : ∀ i, IsQuantumState (X i)) (hk : ∀ i, (H i).PosDef)
    (hu : ∀ i, U.apply (X i ⊗ₖ H i) = Y i ⊗ₖ H i)
    (ha : A.PosSemidef) (hb : Pin A B) (hf : Pin E F)
    (hm : M.PosSemidef) (hp : M ≠ 0)
    (hj : J.IsHermitian) (hq : Q.IsHermitian) (hn : N.IsHermitian)
    (hM : M * J * N * J * M = M)
    (hl : ∀ i, L i * B * A = L i)
    (hr : ∀ i, U.apply (L i ⊗ₖ M) * (Q ⊗ₖ J) = R i ⊗ₖ (M * J))
    (he : (Q ⊗ₖ J) * U.apply (A ⊗ₖ M) * (Q ⊗ₖ J) = E ⊗ₖ (J * M * J)) :
    Comparison X Y L R B F := by
  obtain ⟨c,hc,hn',hm'⟩ := short_normal hm hn hp hM
  obtain ⟨W,hW⟩ := order_channel U hc
  have hcol (i : S) : U.apply (L i ⊗ₖ (c • M)) * (Q ⊗ₖ J) = R i ⊗ₖ (c • M * J) := by
    simpa only [CPTPMap.apply,CPMap.apply,kronecker_smul,Matrix.mul_smul,Matrix.smul_mul,
      ← Finset.smul_sum] using congrArg (c • ·) (hr i)
  have hbot : (Q ⊗ₖ J) * U.apply (A ⊗ₖ (c • M)) * (Q ⊗ₖ J) = E ⊗ₖ (J * (c • M) * J) := by
    simpa only [CPTPMap.apply,CPMap.apply,kronecker_smul,Matrix.mul_smul,Matrix.smul_mul,
      ← Finset.smul_sum] using congrArg (c • ·) he
  have h := order_grid ha hc.1 hj hq hn' hb.psd.isHermitian hf.psd.isHermitian hm'
    hf.bab hl hcol hbot
  have ho := order_system hc.2 hW h
  exact ⟨W,support_range hx hk hu hc hW,ho,order_trace ho⟩

end CatalyticStructure

namespace CatalyticStructure
open Matrix QuantumCommon BlockDiagMemory QCert NoncommutingTargetRates SymmetricCondition
open scoped MatrixOrder ComplexOrder Kronecker
variable {I D G T S : Type} [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D]
  [Fintype G] [DecidableEq G] {A B P : Sq I} {E F Q : Sq D} {J M K N : Sq G}
  {X : T → Sq I} {Y : T → Sq D}
variable {W C Z ρ : Sq G} {p : T → ℝ} {U : CPTPMap (I × G) (D × G)}
  {H : T → Sq G}

theorem Physical.compare {o : T} {L : S → Sq I} {R : S → Sq D} {t : ℝ}
    (a : Physical U K J A Q L R)
    (hx : ∀ i, IsQuantumState (X i)) (hk : ∀ i, (H i).PosDef)
    (hu : ∀ i, U.apply (X i ⊗ₖ H i) = Y i ⊗ₖ H i)
    (hp : Anchor.KernelProj (X o) P) (hq : Anchor.KernelProj (Y o) Q)
    (ha : A.PosSemidef) (hb : Pin A B) (hf : Pin E F)
    (hK : K.PosDef) (hl : ∀ i, L i * B * A = L i)
    (s : S) (ht : 0 < t) (hg : P * L s = t • A) (he : Q * R s = t • E)
    (z : S → ℝ) :
    Comparison X Y (fun i => z i • L i) (fun i => z i • R i) B F := by
  obtain ⟨M,N,hm,hn,hcol,hs,_⟩ := short_matrix hK a.star a.square
    (fun h => a.live (by rw [h,Matrix.mul_zero]))
  have hm' : M ≠ 0 := fun h => a.live (by rw [← hcol,h,Matrix.zero_mul])
  have hd := a.bottom hl hcol (hx o).1 hp hq (hk o) (hu o) s ht hg he
  refine order_complete hx hk hu ha hb hf hm hm' a.star hq.1 hn hs ?_ ?_ hd
  · intro i
    rw [Matrix.smul_mul,Matrix.smul_mul,hl]
  intro i
  simpa only [CPTPMap.apply,CPMap.apply,smul_kronecker,Matrix.mul_smul,Matrix.smul_mul,
    ← Finset.smul_sum] using congrArg (z i • ·) (a.change hl hcol i)

omit [DecidableEq G] in
theorem positive_aux (ht : K.trace = 1) : Nonempty G := by
  by_contra h
  have := not_nonempty_iff.mp h
  simp [Matrix.trace] at ht

omit [DecidableEq D] in
theorem normal_psd {t : ℝ} (ht : 0 < t) {Z : Sq D} (hz : Z.PosSemidef)
    (hq : Q.IsHermitian) (he : Q * Z * Q = t • E) : E.PosSemidef := by
  have h := hz.conjTranspose_mul_mul_same Q
  rw [hq.eq,he] at h
  simpa only [inv_smul_smul₀ ht.ne'] using h.smul (inv_nonneg.mpr ht.le)

end CatalyticStructure

namespace CatalyticStructure
open Matrix QuantumCommon BlockDiagMemory QCert NoncommutingTargetRates SymmetricCondition
open scoped MatrixOrder ComplexOrder Kronecker
variable {I D G T S : Type} [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D]
  [Fintype G] [DecidableEq G] {A B P : Sq I} {E F Q : Sq D} {J M K N : Sq G}
  {X : T → Sq I} {Y : T → Sq D}
variable {W C Z ρ : Sq G} {p : T → ℝ} {U : CPTPMap (I × G) (D × G)}
  {H : T → Sq G}

theorem zero_mass {o : T}
    (hx : ∀ i, IsQuantumState (X i)) (hk : ∀ i, (H i).PosDef)
    (hu : ∀ i, U.apply (X i ⊗ₖ H i) = Y i ⊗ₖ H i)
    (hp : Anchor.KernelProj (X o) P) (hq : Anchor.KernelProj (Y o) Q)
    (i : T) (ht : (H i).trace = 1) (hz : P * X i * P = 0) :
    X i * P = 0 ∧ Y i * Q = 0 := by
  have hX := Anchor.killGram (hx i).1 (B := P) (by rwa [hp.1.eq])
  have eq (j : T) : Anchor.act U.kraus (X j ⊗ₖ H j) = Y j ⊗ₖ H j := hu j
  let R := fun k => (U.kraus k)ᴴ * (Q ⊗ₖ (1 : Sq G))
  have hr (k) : R k = (U.kraus k)ᴴ * (Q ⊗ₖ (1 : Sq G)) := rfl
  have pr := Anchor.anchorKill hp hq hr (hx o).1 (hk o) (eq o)
  have hne : H i ≠ 0 := fun e => by rw [e,trace_zero] at ht; exact zero_ne_one ht
  refine ⟨hX,Anchor.tensorCancel hne ?_⟩
  rw [← Anchor.columnEq hr (eq i),zero_kronecker]
  apply Finset.sum_eq_zero
  intro k _
  rw [Matrix.mul_assoc,← Anchor.insertP pr,hX,zero_kronecker,Matrix.zero_mul,Matrix.mul_zero]

theorem active_family {o : T} {p : S → ℝ}
    (hx : ∀ i, IsQuantumState (X i)) (hk : ∀ i, (H i).PosDef)
    (ht : ∀ i, (H i).trace = 1)
    (hu : ∀ i, U.apply (X i ⊗ₖ H i) = Y i ⊗ₖ H i)
    (hp : Anchor.KernelProj (X o) P) (hq : Anchor.KernelProj (Y o) Q)
    (f : S → T) (s : S) (hs : 0 < p s)
    (hn : ∀ i, 0 ≤ p i) (hg : ∀ i, P * X (f i) * P = p i • A) :
    ∃ J, Physical U (H (f s)) J A Q (fun i => X (f i) * P) (fun i => Y (f i) * Q) ∧
      ∃ E, ∀ i, Q * Y (f i) * Q = p i • E := by
  let _ : Nonempty G := positive_aux (ht o)
  let V := {i : S // 0 < p i}
  obtain ⟨J,h,E,he⟩ := physical_pos (U := U) (p := fun v : V => p v.val)
    (fun i => (hx i).1) hp hq hk hu (fun v : V => f v.val) ⟨s,hs⟩
    (fun v => v.property) (fun v => hg v.val)
  have hz (i : S) (hi : ¬ 0 < p i) := zero_mass hx hk hu hp hq (f i) (ht _)
    ((hg i).trans (by rw [le_antisymm (not_lt.mp hi) (hn i),zero_smul]))
  refine ⟨J,⟨h.star,h.square,h.live,h.wipe,?_⟩,E,?_⟩
  · intro i
    by_cases hi : 0 < p i
    · exact h.col ⟨i,hi⟩
    obtain ⟨h₁,h₂⟩ := hz i hi
    simp [h₁,h₂,CPTPMap.apply,CPMap.apply]
  intro i
  by_cases hi : 0 < p i
  · exact he ⟨i,hi⟩
  rw [Matrix.mul_assoc,(hz i hi).2,Matrix.mul_zero,le_antisymm (not_lt.mp hi) (hn i),zero_smul]

end CatalyticStructure

namespace CatalyticStructure
open Matrix QuantumCommon BlockDiagMemory QCert NoncommutingTargetRates SymmetricCondition
open scoped MatrixOrder ComplexOrder Kronecker
variable {I D G T S : Type} [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D]
  [Fintype G] [DecidableEq G] {A B P : Sq I} {E F Q : Sq D} {J M K N : Sq G}
  {X : T → Sq I} {Y : T → Sq D}
variable {W C Z ρ : Sq G} {p : T → ℝ} {U : CPTPMap (I × G) (D × G)}
  {H : T → Sq G}

theorem kernel_active {p : S → ℝ} (h : CommonCatalytic X Y)
    (hx : ∀ i, IsQuantumState (X i)) (hy : ∀ i, IsQuantumState (Y i))
    (o : T) (hp : Anchor.KernelProj (X o) P) (hq : Anchor.KernelProj (Y o) Q)
    (ha : A.PosSemidef) (ht : A.trace = 1) (hb : Pin A B)
    (f : S → T) (s : S) (hs : 0 < p s)
    (hn : ∀ i, 0 ≤ p i) (hg : ∀ i, P * X (f i) * P = p i • A) (z : S → ℝ) :
    ∃ E F : Sq D, E.PosSemidef ∧ E.trace.re ≤ 1 ∧ Q * E = E ∧
      (∀ i, Q * Y (f i) * Q = p i • E) ∧ Pin E F ∧
      (∀ i, Y (f i) * Q * F * E = Y (f i) * Q) ∧
      Comparison X Y (fun i => z i • (X (f i) * P)) (fun i => z i • (Y (f i) * Q)) B F := by
  let _ : Nonempty T := ⟨o⟩
  obtain ⟨G,_,_,H,hk,ht',U,hu⟩ := common_compress h
  obtain ⟨J,a,E,he⟩ := active_family hx hk ht' hu hp hq f s hs hn hg
  have hE := normal_psd hs (hy _).1 hq.1 (he s)
  obtain ⟨F,hF⟩ := pin_of_psd hE
  refine ⟨E,F,hE,support_trace hx hk hu hp hq (hg s) (he s) ht (ht' _) hs,?_,he,hF,
    fun i => pin_column (hy _).1 hq.1 (he i) hF,?_⟩
  · apply smul_right_injective _ hs.ne'
    change p s • (Q * E) = p s • E
    rw [← Matrix.mul_smul,← he s,← Matrix.mul_assoc,← Matrix.mul_assoc,kernel_square hq]
  exact a.compare hx hk hu hp hq ha hb hF (hk _)
    (fun i => pin_column (hx _).1 hp.1 (hg i) hb)
    s hs (by rw [← Matrix.mul_assoc,hg]) (by rw [← Matrix.mul_assoc,he]) z

end CatalyticStructure

namespace CatalyticStructure
open Matrix QuantumCommon BlockDiagMemory QCert NoncommutingTargetRates SymmetricCondition
open scoped MatrixOrder ComplexOrder Kronecker
variable {I D G T S : Type} [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D]
  [Fintype G] [DecidableEq G] {A B P : Sq I} {E F Q : Sq D} {J M K N : Sq G}
  {X : T → Sq I} {Y : T → Sq D}
variable {W C Z ρ : Sq G} {p : T → ℝ} {U : CPTPMap (I × G) (D × G)}
  {H : T → Sq G}

theorem kernel_order [Nonempty S] (h : CommonCatalytic X Y)
    (hx : ∀ i, IsQuantumState (X i)) (hy : ∀ i, IsQuantumState (Y i))
    (o : T) (hp : Anchor.KernelProj (X o) P) (hq : Anchor.KernelProj (Y o) Q)
    (f : S → T) (p : S → ℝ)
    (hm : ∀ i, p i = Anchor.mass P (X (f i))) (hs : ∀ i, 0 < p i)
    (hg : ∀ i, P * X (f i) * P = p i • A) :
    ∃ (E : Sq D) (B : Sq I) (F : Sq D), A.PosSemidef ∧ A.trace = 1 ∧
      E.PosSemidef ∧ E.trace.re ≤ 1 ∧ Q * E = E ∧ (∀ i, Q * Y (f i) * Q = p i • E) ∧
      Pin A B ∧ Pin E F ∧
      Comparison X Y (fun i => (p i)⁻¹ • (X (f i) * P))
        (fun i => (p i)⁻¹ • (Y (f i) * Q)) B F := by
  obtain ⟨i⟩ := ‹Nonempty S›
  have ha := normal_psd (hs i) (hx (f i)).1 hp.1 (hg i)
  have he : A.trace = 1 := by
    have h' := hm i
    rw [Anchor.mass,hg,trace_smul,Complex.real_smul,Complex.mul_re,Complex.ofReal_re,
        Complex.ofReal_im,zero_mul,sub_zero] at h'
    exact Complex.ext (mul_left_cancel₀ (hs i).ne' (h'.symm.trans (mul_one _).symm))
      (Complex.nonneg_iff.mp ha.trace_nonneg).2.symm
  obtain ⟨B,hb⟩ := pin_of_psd ha
  obtain ⟨E,F,hE,hle,hqE,heq,hF,_,hc⟩ :=
    kernel_active h hx hy o hp hq ha he hb f i (hs i) (fun j => (hs j).le) hg
      (fun j => (p j)⁻¹)
  exact ⟨E,B,F,ha,he,hE,hle,hqE,heq,hb,hF,hc⟩

end CatalyticStructure

namespace CatalyticStructure
open Matrix QuantumCommon BlockDiagMemory QCert
open scoped MatrixOrder ComplexOrder Kronecker
variable {I D T S : Type} [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D]
    {X : T → Sq I} {Y : T → Sq D} {B : Sq I} {F : Sq D}
    {L : S → Sq I} {R : S → Sq D}

theorem pin_unique {I : Type} [Fintype I] {A B C : Sq I}
    (h : Pin A B) (k : Pin A C) : B = C := by
  have h₁ : A * B = A * C := by
    calc
      _ = A * C * A * B := by rw [k.aba]
      _ = C * (A * B * A) := by rw [k.same,Matrix.mul_assoc C A A,Matrix.mul_assoc C (A*A) B,
        Matrix.mul_assoc A A B,h.same,← Matrix.mul_assoc A B A,← h.same]
      _ = _ := by rw [h.aba,k.same]
  calc
    _ = B * (A * B) := by rw [← Matrix.mul_assoc,h.bab]
    _ = C := by rw [h₁,← Matrix.mul_assoc,← h.same,h₁,k.same,k.bab]

variable [Fintype S]

omit [DecidableEq I] in
theorem kernel_sum (L : S → Sq I) (B : Sq I) (c : S → ℂ) :
    trace ((∑ i, c i • L i) * B * (∑ i, c i • L i)ᴴ) =
      star (star c) ⬝ᵥ ((Matrix.of fun i j => trace (L i * B * (L j)ᴴ)) *ᵥ star c) := by
  simp only [conjTranspose_sum,conjTranspose_smul,Matrix.sum_mul,
    Matrix.smul_mul,Matrix.mul_smul,trace_sum,trace_smul,smul_eq_mul,
    star_star,dotProduct,mulVec,of_apply,Pi.star_apply,Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

theorem Comparison.weighted (h : Comparison X Y L R B F) (c : S → ℂ) :
    trace ((∑ i, c i • R i) * F * (∑ i, c i • R i)ᴴ) ≤
      trace ((∑ i, c i • L i) * B * (∑ i, c i • L i)ᴴ) := by
  obtain ⟨_,_,_,hc⟩ := h
  have h' := (Matrix.le_iff.mp hc).dotProduct_mulVec_nonneg (star c)
  rwa [sub_mulVec,dotProduct_sub,sub_nonneg,← kernel_sum,← kernel_sum] at h'

end CatalyticStructure
