import CatInvariant

namespace CatalyticStructure
open Matrix QuantumCommon BlockDiagMemory QCert NoncommutingTargetRates SymmetricCondition
open scoped MatrixOrder ComplexOrder Kronecker
variable {I D G T S : Type} [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D]
  [Fintype G] [DecidableEq G] {A B P : Sq I} {E F Q : Sq D} {J M K N : Sq G}
  {X : T → Sq I} {Y : T → Sq D}
variable {W C Z ρ : Sq G} {p : T → ℝ} {U : CPTPMap (I × G) (D × G)}
  {H : T → Sq G}

structure White (K W C : Sq G) : Prop where
  fact : W * Wᴴ = K
  left : C * W = 1
  right : W * C = 1
  reg : IsUnit C

theorem white_exists (hk : K.PosDef) : ∃ W C : Sq G, White K W C := by
  let W := CFC.sqrt K
  have he : W * Wᴴ = K := Anchor.rootOther hk.posSemidef
  have hu : IsUnit W := isUnit_of_mul_isUnit_left (show IsUnit (W * Wᴴ) from he.symm ▸ hk.isUnit)
  obtain ⟨C,hw,hc⟩ := isUnit_iff_exists.mp hu
  exact ⟨W,C,he,hc,hw,isUnit_iff_exists.mpr ⟨W,hc,hw⟩⟩

theorem White.star (w : White K W C) : Wᴴ * Cᴴ = 1 := by
  rw [← conjTranspose_mul,w.left,conjTranspose_one]

theorem White.unit (w : White K W C) : C * K * Cᴴ = 1 := by
  rw [← w.fact,← Matrix.mul_assoc,w.left,Matrix.one_mul,w.star]

theorem White.undo (w : White K W C) (Z : Sq G) :
    W * (C * Z * Cᴴ) * Wᴴ = Z := by
  rw [← Matrix.mul_assoc,← Matrix.mul_assoc,w.right,Matrix.one_mul,
    Matrix.mul_assoc,← conjTranspose_mul,w.right,conjTranspose_one,Matrix.mul_one]

theorem White.cast_pos (w : White K W C) (hz : Z.PosDef) :
    (C * Z * Cᴴ).PosDef :=
  (hz.posSemidef.mul_mul_conjTranspose_same C).posDef_iff_isUnit.mpr
    ((w.reg.mul hz.isUnit).mul ((Matrix.isUnit_conjTranspose C).mpr w.reg))

scoped notation "WhiteOp" => (fun {I D G : Type} [Fintype I] [DecidableEq I]
    [Fintype D] [DecidableEq D] [Fintype G] (W C : Sq G)
    (V : Matrix (D × G) (I × G) ℂ) => ((1 : Sq D) ⊗ₖ C) * V * ((1 : Sq I) ⊗ₖ W))

theorem white_action (W C : Sq G) (Z : Sq G) (A : Sq I)
    (U : CPTPMap (I × G) (D × G)) :
    Anchor.act (fun t => WhiteOp W C (U.kraus t)) (A ⊗ₖ Z) =
      ((1 : Sq D) ⊗ₖ C) * U.apply (A ⊗ₖ (W * Z * Wᴴ)) * ((1 : Sq D) ⊗ₖ Cᴴ) := by
  have h : ((1 : Sq I) ⊗ₖ W) * (A ⊗ₖ Z) * ((1 : Sq I) ⊗ₖ W)ᴴ =
      A ⊗ₖ (W * Z * Wᴴ) := by
    rw [conjTranspose_kronecker,conjTranspose_one,← mul_kronecker_mul,← mul_kronecker_mul,
      Matrix.one_mul,Matrix.mul_one]
  rw [← h]
  simp only [Anchor.act,CPTPMap.apply,CPMap.apply,conjTranspose_mul,conjTranspose_kronecker,
    conjTranspose_one,Matrix.mul_sum,Matrix.sum_mul,Matrix.mul_assoc]

end CatalyticStructure

namespace CatalyticStructure
open Matrix QuantumCommon BlockDiagMemory QCert NoncommutingTargetRates SymmetricCondition
open scoped MatrixOrder ComplexOrder Kronecker
variable {I D G T S : Type} [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D]
  [Fintype G] [DecidableEq G] {A B P : Sq I} {E F Q : Sq D} {J M K N : Sq G}
  {X : T → Sq I} {Y : T → Sq D}
variable {W C Z ρ : Sq G} {p : T → ℝ} {U : CPTPMap (I × G) (D × G)}
  {H : T → Sq G}

theorem White.pull (w : White K W C) (L : Sq I) (R : Sq D)
    (h : (∑ t, WhiteOp W C (U.kraus t) * (L ⊗ₖ (1 : Sq G)) *
      ((WhiteOp W C (U.kraus t))ᴴ * (Q ⊗ₖ (1 : Sq G)))) * ((1 : Sq D) ⊗ₖ ρ) = R ⊗ₖ ρ) :
    U.apply (L ⊗ₖ K) * (Q ⊗ₖ (Cᴴ * ρ)) = R ⊗ₖ (K * (Cᴴ * ρ)) := by
  simp only [← Matrix.mul_assoc,← Matrix.sum_mul] at h
  change Anchor.act (fun t => WhiteOp W C (U.kraus t)) (L ⊗ₖ (1 : Sq G)) *
    (Q ⊗ₖ (1 : Sq G)) * ((1 : Sq D) ⊗ₖ ρ) = R ⊗ₖ ρ at h
  rw [white_action,Matrix.mul_one,w.fact,Matrix.mul_assoc _ (Q ⊗ₖ _),
    ← mul_kronecker_mul,Matrix.mul_one,Matrix.one_mul,Matrix.mul_assoc _ _ (Q ⊗ₖ ρ),
    ← mul_kronecker_mul, Matrix.one_mul] at h
  have hh := congrArg (fun Z => ((1 : Sq D) ⊗ₖ W) * Z) h
  rw [← Matrix.mul_assoc,← Matrix.mul_assoc,← mul_kronecker_mul,w.right,
    Matrix.one_mul,one_kronecker_one,Matrix.one_mul,← mul_kronecker_mul,Matrix.one_mul] at hh
  have e : K * (Cᴴ * ρ) = W * ρ := by
    rw [← w.fact,Matrix.mul_assoc W,← Matrix.mul_assoc Wᴴ,w.star,Matrix.one_mul]
  rwa [e]

theorem White.wipe (w : White K W C) (V : Matrix (D × G) (I × G) ℂ)
    (h : ∀ Z : Sq G, Z * ρ = 0 →
      (A ⊗ₖ Z) * ((WhiteOp W C V)ᴴ * (Q ⊗ₖ (1 : Sq G))) *
        ((1 : Sq D) ⊗ₖ ρ) = 0)
    (hz : Z * (Cᴴ * ρ) = 0) :
    (A ⊗ₖ Z) * Vᴴ * (Q ⊗ₖ (Cᴴ * ρ)) = 0 := by
  have h' := h (Z * Cᴴ) (by rwa [Matrix.mul_assoc])
  dsimp only at h'
  rw [conjTranspose_mul,conjTranspose_mul,conjTranspose_kronecker,
    conjTranspose_kronecker,conjTranspose_one,conjTranspose_one] at h'
  have eq : Cᴴ * Wᴴ = 1 := by rw [← conjTranspose_mul,w.right,conjTranspose_one]
  simp only [← Matrix.mul_assoc,← mul_kronecker_mul,Matrix.mul_one,
    Matrix.mul_assoc Z,eq] at h'
  simp only [Matrix.mul_assoc,← mul_kronecker_mul,Matrix.mul_one,Matrix.one_mul] at h' ⊢
  exact h'

end CatalyticStructure

namespace CatalyticStructure
open Matrix QuantumCommon BlockDiagMemory QCert NoncommutingTargetRates SymmetricCondition
open scoped MatrixOrder ComplexOrder Kronecker
variable {I D G T S : Type} [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D]
  [Fintype G] [DecidableEq G] {A B P : Sq I} {E F Q : Sq D} {J M K N : Sq G}
  {X : T → Sq I} {Y : T → Sq D}
variable {W C Z ρ : Sq G} {p : T → ℝ} {U : CPTPMap (I × G) (D × G)}
  {H : T → Sq G}

structure Physical (U : CPTPMap (I × G) (D × G)) (K J : Sq G) (A : Sq I)
    (Q : Sq D) (L : T → Sq I) (R : T → Sq D) : Prop where
  star : Jᴴ = J
  square : J * J = J
  live : K * J ≠ 0
  wipe : ∀ Z : Sq G, Z * J = 0 → ∀ t, (A ⊗ₖ Z) * (U.kraus t)ᴴ * (Q ⊗ₖ J) = 0
  col : ∀ i, U.apply (L i ⊗ₖ K) * (Q ⊗ₖ J) = R i ⊗ₖ (K * J)

theorem physical_range {L : T → Sq I} {R : T → Sq D} (hk : K.PosDef)
    (hn : Z ≠ 0)
    (hw : ∀ M : Sq G, M * Z = 0 → ∀ t, (A ⊗ₖ M) * (U.kraus t)ᴴ * (Q ⊗ₖ Z) = 0)
    (h : ∀ i, U.apply (L i ⊗ₖ K) * (Q ⊗ₖ Z) = R i ⊗ₖ (K * Z)) :
    ∃ J, Physical U K J A Q L R := by
  let J := Ortho (LinearMap.range Z.mulVecLin)
  obtain ⟨hj,he,hr⟩ := ortho_spec (LinearMap.range Z.mulVecLin)
  have hf : J * Z = Z := projection_mul_of_le he hr.ge
  obtain ⟨C,hc⟩ := Anchor.factorCols hr.le
  change Z * C = J at hc
  refine ⟨J,hj,he,?_,?_,?_⟩
  · intro eq
    have hz := congrArg (fun x => K⁻¹ * x) eq
    rw [← Matrix.mul_assoc,nonsing_inv_mul K ((isUnit_iff_isUnit_det K).mp hk.isUnit),
      Matrix.one_mul,Matrix.mul_zero] at hz
    rw [hz,Matrix.zero_mul] at hf
    exact hn hf.symm
  · intro M hm t
    have hu := hw M (by rw [← hf,← Matrix.mul_assoc,hm,Matrix.zero_mul]) t
    rw [← hc,← Matrix.mul_one Q, mul_kronecker_mul Q 1 Z C,← Matrix.mul_assoc,hu,Matrix.zero_mul]
  intro i
  have hu := congrArg (fun x => x * ((1 : Sq D) ⊗ₖ C)) (h i)
  rwa [Matrix.mul_assoc,← mul_kronecker_mul,← mul_kronecker_mul,Matrix.mul_one,
    Matrix.mul_one,Matrix.mul_assoc,hc] at hu

end CatalyticStructure

namespace CatalyticStructure
open Matrix QuantumCommon BlockDiagMemory QCert NoncommutingTargetRates SymmetricCondition
open scoped MatrixOrder ComplexOrder Kronecker
variable {I D G T S : Type} [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D]
  [Fintype G] [DecidableEq G] {A B P : Sq I} {E F Q : Sq D} {J M K N : Sq G}
  {X : T → Sq I} {Y : T → Sq D}
variable {W C Z ρ : Sq G} {p : T → ℝ} {U : CPTPMap (I × G) (D × G)}
  {H : T → Sq G}

theorem physical_pos {o : T} [Nonempty G]
    (hx : ∀ i, (X i).PosSemidef) (hp : Anchor.KernelProj (X o) P)
    (hq : Anchor.KernelProj (Y o) Q)
    (hk : ∀ i, (H i).PosDef)
    (hu : ∀ i, U.apply (X i ⊗ₖ H i) = Y i ⊗ₖ H i)
    (f : S → T) (s : S) {p : S → ℝ}
    (hs : ∀ i, 0 < p i) (hg : ∀ i, P * X (f i) * P = p i • A) :
    ∃ J, Physical U (H (f s)) J A Q (fun i => X (f i) * P) (fun i => Y (f i) * Q) ∧
      ∃ E, ∀ i, Q * Y (f i) * Q = p i • E := by
  obtain ⟨W,C,w⟩ := white_exists (hk (f s))
  let V := fun t => WhiteOp W C (U.kraus t)
  let H' := fun i => C * H i * Cᴴ
  have eq (i : T) : Anchor.act V (X i ⊗ₖ H' i) = Y i ⊗ₖ H' i :=
    Anchor.frameAct (w.undo _) rfl (show Anchor.act U.kraus _ = _ from hu i)
  have hK (i : T) : (H' i).PosDef := w.cast_pos (hk i)
  let R := fun t => (V t)ᴴ * (Q ⊗ₖ (1 : Sq G))
  have pr := Anchor.anchorKill hp hq (fun _ => rfl) (hx o) (hK o) (eq o)
  obtain ⟨ρ,hn,hw,hh⟩ := reduce_stable (X := X ∘ f) (Y := Y ∘ f) (H := H' ∘ f)
    (V := V) (R := R) s hp.1 hq.1 (fun _ => rfl) pr (fun i => hx (f i)) hs hg w.unit
    (fun i => hK (f i)) (fun i => eq (f i))
  have hρ : Cᴴ * ρ ≠ 0 := by
    intro he
    have h := congrArg (fun x => Wᴴ * x) he
    rw [← Matrix.mul_assoc,w.star,Matrix.one_mul,Matrix.mul_zero] at h
    exact hn h
  obtain ⟨J,hJ⟩ := physical_range (U := U) (A := A) (Q := Q)
    (L := fun i => X (f i) * P) (R := fun i => Y (f i) * Q) (hk _) hρ
    (fun _ hz t => w.wipe _ (fun Z hZ => hw Z hZ t) hz) (fun i => w.pull _ _ (hh i).1)
  exact ⟨J,hJ,Anchor.normalized s hn hs hg (fun i => (hh i).2)⟩

end CatalyticStructure

namespace CatalyticStructure
open Matrix QuantumCommon BlockDiagMemory QCert NoncommutingTargetRates SymmetricCondition
open scoped MatrixOrder ComplexOrder Kronecker
variable {I D G T S : Type} [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D]
  [Fintype G] [DecidableEq G] {A B P : Sq I} {E F Q : Sq D} {J M K N : Sq G}
  {X : T → Sq I} {Y : T → Sq D}
variable {W C Z ρ : Sq G} {p : T → ℝ} {U : CPTPMap (I × G) (D × G)}
  {H : T → Sq G}

theorem proj_frame (hj : Jᴴ = J) (he : J * J = J) (hn : J ≠ 0) :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (C : Matrix G V ℂ),
      Cᴴ * C = 1 ∧ C * Cᴴ = J := by
  have hp := posSemidef_conjTranspose_mul_self J
  rw [hj,he] at hp
  obtain ⟨V,_,_,_,C,hc,hf,hd⟩ := frame_support_single hp hn
  have hg := congrArg Matrix.conjTranspose hf
  rw [conjTranspose_mul,conjTranspose_mul,conjTranspose_conjTranspose,hj] at hg
  let Z := Cᴴ * J * C
  have hz : Z * Z = Z := by
    unfold Z
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc,Matrix.mul_assoc (Cᴴ*J),
      Matrix.mul_assoc (Cᴴ*J),hf,Matrix.mul_assoc Cᴴ,he]
  have h : Z = 1 := by
    apply hd.isUnit.mul_right_inj.mp
    rw [Matrix.mul_one]
    exact hz
  refine ⟨V,inferInstance,inferInstance,C,hc,?_⟩
  have ha := congrArg (fun A => C * A * Cᴴ) h
  unfold Z at ha
  rw [← Matrix.mul_assoc,← Matrix.mul_assoc,hf,Matrix.mul_assoc,hg,Matrix.mul_one] at ha
  exact ha.symm

end CatalyticStructure

namespace CatalyticStructure
open Matrix QuantumCommon BlockDiagMemory QCert NoncommutingTargetRates SymmetricCondition
open scoped MatrixOrder ComplexOrder Kronecker
variable {I D G T S : Type} [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D]
  [Fintype G] [DecidableEq G] {A B P : Sq I} {E F Q : Sq D} {J M K N : Sq G}
  {X : T → Sq I} {Y : T → Sq D}
variable {W C Z ρ : Sq G} {p : T → ℝ} {U : CPTPMap (I × G) (D × G)}
  {H : T → Sq G}

theorem short_matrix (hk : K.PosDef) (hj : Jᴴ = J) (he : J * J = J) (hn : J ≠ 0) :
    ∃ M N : Sq G, M.PosSemidef ∧ N.IsHermitian ∧ M * J = K * J ∧
      M * J * N * J * M = M ∧
      ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (C : Matrix G V ℂ),
        Cᴴ * C = 1 ∧ C * Cᴴ = J ∧ (Cᴴ * K * C).PosDef ∧
          M = K * C * (Cᴴ * K * C)⁻¹ * Cᴴ * K := by
  obtain ⟨V,_,_,C,hc,hf⟩ := proj_frame hj he hn
  let R := Cᴴ * K * C
  have hi : Function.Injective C.mulVec := by
    intro x y e
    simpa only [Matrix.mulVec_mulVec,hc,Matrix.one_mulVec] using congrArg Cᴴ.mulVec e
  have hr : R.PosDef := hk.conjTranspose_mul_mul_same hi
  let N := C * R⁻¹ * Cᴴ
  let M := K * N * K
  have hN : N.PosSemidef := hr.inv.posSemidef.mul_mul_conjTranspose_same C
  have hM : M.PosSemidef := by
    have h := hN.mul_mul_conjTranspose_same K
    rwa [hk.isHermitian.eq] at h
  have hjn : J * N = N := by
    unfold N
    rw [← hf,← Matrix.mul_assoc,← Matrix.mul_assoc,Matrix.mul_assoc C Cᴴ C,hc,Matrix.mul_one]
  have hnj : N * J = N := by
    simpa only [conjTranspose_mul,hj,hN.isHermitian.eq] using congrArg Matrix.conjTranspose hjn
  have hm : M * J = K * J := by
    have hc' : N * K * C = C := by
      have hr' := nonsing_inv_mul R ((isUnit_iff_isUnit_det R).mp hr.isUnit)
      unfold N
      rw [Matrix.mul_assoc,Matrix.mul_assoc,Matrix.mul_assoc,
        ← Matrix.mul_assoc Cᴴ,hr',Matrix.mul_one]
    unfold M
    rw [← hf,← Matrix.mul_assoc,← Matrix.mul_assoc K C,Matrix.mul_assoc K N,
      Matrix.mul_assoc K (N*K),hc']
  have hm' : J * M = J * K := by
    simpa only [conjTranspose_mul,hj,hM.isHermitian.eq,hk.isHermitian.eq]
      using congrArg Matrix.conjTranspose hm
  refine ⟨M,N,hM,hN.isHermitian,hm,?_,V,inferInstance,inferInstance,C,hc,hf,hr,?_⟩
  · rw [hm,Matrix.mul_assoc _ J M,hm',Matrix.mul_assoc K J N,hjn,← Matrix.mul_assoc,
      Matrix.mul_assoc K N J,hnj]
  · simp only [M,N,R,Matrix.mul_assoc]

end CatalyticStructure
