import CatRates
import AnchorCoherenceObstruction

namespace CatalyticStructure
open Matrix QuantumCommon BlockDiagMemory QCert NoncommutingTargetRates SymmetricCondition
open scoped MatrixOrder ComplexOrder Kronecker
variable {I D G T S : Type} [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D]
  [Fintype G] [DecidableEq G] {A B P : Sq I} {E F Q : Sq D} {J M K N : Sq G}
  {X : T → Sq I} {Y : T → Sq D}

structure Pin (A B : Sq I) : Prop where
  psd : B.PosSemidef
  aba : A * B * A = A
  bab : B * A * B = B
  same : A * B = B * A

theorem pin_of_psd (ha : A.PosSemidef) : ∃ B : Sq I, Pin A B := by
  let P := Ortho (LinearMap.range A.mulVecLin)
  obtain ⟨hp,he,hr⟩ := ortho_spec (LinearMap.range A.mulVecLin)
  change Pᴴ = P at hp
  have hn : P * A = A := projection_mul_of_le he hr.ge
  have hl : A * P = A := by
    simpa only [conjTranspose_mul,hp,ha.isHermitian.eq] using
      congrArg Matrix.conjTranspose hn
  obtain ⟨C,hc⟩ := Anchor.factorCols hr.le
  let B := P * C
  have hab : A * B = P := by unfold B; rw [← Matrix.mul_assoc,hl,hc]
  have hb : P * B = B := by unfold B; rw [← Matrix.mul_assoc,he]
  have hba : Bᴴ * A = P := by
    simpa only [conjTranspose_mul,ha.isHermitian.eq,hp] using congrArg Matrix.conjTranspose hab
  have hz := ha.conjTranspose_mul_mul_same B
  rw [hba,hb] at hz
  rw [hz.isHermitian.eq] at hba
  exact ⟨B,hz,by rw [hab,hn],by rw [hba,hb],hab.trans hba.symm⟩

theorem pin_column {Z : Sq I} (hz : Z.PosSemidef) (hp : P.IsHermitian)
    {t : ℝ} (h : P * Z * P = t • A) (b : Pin A B) :
    Z * P * B * A = Z * P := by
  let C := P * (B*A-1)
  have h₁ : A * (B*A-1) = 0 := by rw [Matrix.mul_sub,← Matrix.mul_assoc,b.aba,
    Matrix.mul_one,sub_self]
  have he : Cᴴ * Z * C = 0 := by
    unfold C
    rw [conjTranspose_mul,hp.eq,Matrix.mul_assoc _ P,Matrix.mul_assoc,← Matrix.mul_assoc (P*Z),h,Matrix.smul_mul,h₁,smul_zero,Matrix.mul_zero]
  have hv := Anchor.killGram hz he
  unfold C at hv
  rwa [← Matrix.mul_assoc,Matrix.mul_sub,Matrix.mul_one,← Matrix.mul_assoc,sub_eq_zero] at hv

end CatalyticStructure

namespace CatalyticStructure
open Matrix Anchor
open scoped MatrixOrder ComplexOrder Kronecker
variable {G I J T : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  [Fintype G] [DecidableEq G] [Fintype T]

omit [DecidableEq G] in
theorem dual_wipe {U : T → Sq G} {ρ Z : Sq G} {c : ℂ}
    (ps : ρ.PosSemidef) (e : dual U ρ = c • ρ) (hz : Z * ρ = 0) (t : T) :
    Z * U t * ρ = 0 := by
  have he : (∑ t, (Z * U t) * ρ * (Z * U t)ᴴ) = 0 := by
    have q : Z * (∑ t, U t * ρ * (U t)ᴴ) * Zᴴ = 0 := by
      change Z * dual U ρ * Zᴴ = 0
      rw [e,Matrix.mul_smul,hz,smul_zero,Matrix.zero_mul]
    simpa only [conjTranspose_mul,Matrix.mul_sum,Matrix.sum_mul,Matrix.mul_assoc] using q
  have h := splitZero (fun t => ps.mul_mul_conjTranspose_same (Z * U t)) he t
  have q := killGram ps (B := (Z * U t)ᴴ) (by rwa [conjTranspose_conjTranspose])
  simpa only [conjTranspose_mul,conjTranspose_conjTranspose,ps.isHermitian.eq,
    conjTranspose_zero] using congrArg Matrix.conjTranspose q

theorem sliced {G I J T : Type} [Fintype G] [DecidableEq G] [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J] [Fintype T] (W : T → Matrix (I × G) (J × G) ℂ) :
    let R := fun t : T × I × J => slice (W t.1) t.2.1 t.2.2;
      (∀ (H : Sq G) (D : Sq J), (∑ t, (W t)ᴴ * ((1 : Sq I) ⊗ₖ H) * W t) = D ⊗ₖ H →
        L R H = D.trace • H) ∧
      ∀ (H ρ : Sq G), (∀ t, H * R t * ρ = R t * H * ρ) →
        ∀ t, ((1 : Sq I) ⊗ₖ H) * W t * ((1 : Sq J) ⊗ₖ ρ) =
          W t * ((1 : Sq J) ⊗ₖ H) * ((1 : Sq J) ⊗ₖ ρ) := by
  intro R
  constructor
  · intro H D h
    have row (j : J) :
        (∑ t, ∑ i, (slice (W t) i j)ᴴ * H * slice (W t) i j) = D j j • H := by
      rw [← sliceTensor, ← h, sliceSum]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [sliceMul]
      simp only [sliceRight, sliceStar]
    simp only [R,L,Fintype.sum_prod_type,Matrix.trace,diag_apply,Finset.sum_smul,← row]
    rw [Finset.sum_comm (s := (Finset.univ : Finset J))]
    exact Finset.sum_congr rfl fun t _ => Finset.sum_comm
  · intro H ρ h t
    refine sliceExt fun i j => ?_
    rw [sliceRight, sliceRight, sliceLeft, sliceRight]
    exact h (t,i,j)


omit [DecidableEq G] in
theorem fixed_kill (W : T → Matrix (I × G) (J × G) ℂ)
    {ρ Z : Sq G} {c : ℂ} (ps : ρ.PosSemidef)
    (e : dual (fun t : T × I × J => slice (W t.1) t.2.1 t.2.2) ρ = c • ρ)
    (hz : Z * ρ = 0) (t : T) :
    ((1 : Sq I) ⊗ₖ Z) * W t * ((1 : Sq J) ⊗ₖ ρ) = 0 := by
  apply sliceExt
  intro i j
  rw [sliceRight,sliceLeft]
  exact dual_wipe ps e hz (t,i,j)

end CatalyticStructure

namespace CatalyticStructure
open Anchor
open Matrix
open scoped MatrixOrder ComplexOrder Kronecker

variable {I J G T E : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  [Fintype G] [DecidableEq G] [Fintype T]
  {V : T → Matrix (J × G) (I × G) ℂ} {R : T → Matrix (I × G) (J × G) ℂ}
  {P A : Sq I} {Q : Sq J} {H : E → Sq G} {X : E → Sq I} {Y : E → Sq J} {p : E → ℝ}

theorem reduce_stable [Nonempty G] (i₀ : E)
    (hp : P.IsHermitian) (hq : Q.IsHermitian)
    (r : ∀ t, R t = (V t)ᴴ * (Q ⊗ₖ (1 : Sq G)))
    (pr : ∀ t, (P ⊗ₖ (1 : Sq G)) * R t = R t)
    (hx : ∀ i, (X i).PosSemidef)
    (mass : ∀ i, 0 < p i) (grp : ∀ i, P * X i * P = p i • A)
    (unit : H i₀ = 1) (ph : ∀ i, (H i).PosDef)
    (eq : ∀ i, act V (X i ⊗ₖ H i) = Y i ⊗ₖ H i) :
    ∃ ρ : Sq G, ρ ≠ 0 ∧
      (∀ Z : Sq G, Z * ρ = 0 → ∀ t, (A ⊗ₖ Z) * R t * ((1 : Sq J) ⊗ₖ ρ) = 0) ∧ ∀ i,
      (∑ t, V t * ((X i * P) ⊗ₖ (1 : Sq G)) * R t) * ((1 : Sq J) ⊗ₖ ρ) = (Y i * Q) ⊗ₖ ρ ∧
      (∑ t, (R t)ᴴ * ((P * X i * P) ⊗ₖ (1 : Sq G)) * R t) * ((1 : Sq J) ⊗ₖ ρ) =
        (Q * Y i * Q) ⊗ₖ ρ := by
  have pa : A.PosSemidef := by
    have pc := (hx i₀).conjTranspose_mul_mul_same P
    rw [hp.eq,grp] at pc
    simpa only [inv_smul_smul₀ (mass i₀).ne'] using pc.smul (inv_nonneg.mpr (mass i₀).le)
  let W := fun t => (CFC.sqrt A ⊗ₖ (1 : Sq G)) * R t
  let D := fun i => (p i)⁻¹ • (Q * Y i * Q)
  let U := fun t : T × I × J => slice (W t.1) t.2.1 t.2.2
  obtain ⟨read,restore⟩ := sliced W
  have fixed (i : E) : L U (H i) = (D i).trace • H i := by
    apply read
    have comp := compressEq hp hq r pr (eq i)
    rw [grp] at comp
    apply smul_right_injective _ (mass i).ne'
    simp only [D,smul_kronecker,smul_inv_smul₀ (mass i).ne']
    rw [← comp]
    simp only [W,sandwich pa,smul_kronecker,Matrix.mul_smul, Matrix.smul_mul, Finset.smul_sum]
  have un := fixed i₀
  rw [unit] at un
  obtain ⟨ρ,ps,n,e,mx⟩ := invariant U _ un
  refine ⟨ρ,n,?_,fun i => ?_⟩
  · intro Z hz t
    have hh := congrArg (fun M => ((CFC.sqrt A)ᴴ ⊗ₖ (1 : Sq G)) * M)
      (fixed_kill W ps e hz t)
    unfold W at hh
    simpa only [← Matrix.mul_assoc,← mul_kronecker_mul,Matrix.mul_one,Matrix.one_mul,
      rootGram pa,Matrix.mul_zero] using hh
  have fi := fixed i
  rw [sameScale ps n e (ph i) fi] at fi
  have hh := (ph i).isHermitian
  have comm := intertwine ps e un hh fi
  have ps' := ps.mul_mul_conjTranspose_same (H i)
  rw [hh.eq] at ps'
  obtain ⟨_,D',d⟩ := supportOnto ps (ph i) (mx _ ps' (carry ps e hh comm))
  exact afterSlide hp hq r pr (eq i) d
    (fun t => collapse hp (hx i) (grp i) pa (restore _ _ comm t) d)

end CatalyticStructure
