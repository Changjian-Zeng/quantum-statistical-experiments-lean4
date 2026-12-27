import Coherence.Columns

namespace CatSepAnchor
open Matrix
open scoped MatrixOrder ComplexOrder Kronecker

variable {I J G T E : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  [Fintype G] [DecidableEq G] [Fintype T]
  {V : T → Matrix (J × G) (I × G) ℂ} {R : T → Matrix (I × G) (J × G) ℂ}
  {P A : Sq I} {Q : Sq J} {H : E → Sq G} {X : E → Sq I} {Y : E → Sq J} {p : E → ℝ}

omit [DecidableEq I] [DecidableEq J] [Fintype I] [Fintype J] [Fintype G] [DecidableEq G] in
theorem tensorCancel {B C : Sq I} {ρ : Sq G} (hn : ρ ≠ 0) (e : B ⊗ₖ ρ = C ⊗ₖ ρ) : B = C := by
  ext i j
  have t := congrArg (fun M => slice M i j) e
  rw [sliceTensor,sliceTensor] at t
  exact smul_left_injective ℂ hn t

omit [DecidableEq I] in
lemma afterSlide {U : Sq I} {D M ρ : Sq G} {Z : Sq J}
    (hp : P.IsHermitian) (hq : Q.IsHermitian)
    (r : ∀ t, R t = (V t)ᴴ * (Q ⊗ₖ (1 : Sq G)))
    (pr : ∀ t, (P ⊗ₖ (1 : Sq G)) * R t = R t)
    (eq : act V (U ⊗ₖ M) = Z ⊗ₖ M)
    (e : M * ρ * D = ρ)
    (slide : ∀ t, ((U * P) ⊗ₖ M) * R t * ((1 : Sq J) ⊗ₖ (ρ * D)) =
      ((U * P) ⊗ₖ (1 : Sq G)) * R t * ((1 : Sq J) ⊗ₖ ρ)) :
    (∑ t, V t * ((U * P) ⊗ₖ (1 : Sq G)) * R t) * ((1 : Sq J) ⊗ₖ ρ) = (Z * Q) ⊗ₖ ρ ∧
    (∑ t, (R t)ᴴ * ((P * U * P) ⊗ₖ (1 : Sq G)) * R t) * ((1 : Sq J) ⊗ₖ ρ) =
      (Q * Z * Q) ⊗ₖ ρ := by
  have one : (∑ t, V t * ((U * P) ⊗ₖ (1 : Sq G)) * R t) * ((1 : Sq J) ⊗ₖ ρ) =
      (Z * Q) ⊗ₖ ρ := by
    have c := congrArg (fun F => F * ((1 : Sq J) ⊗ₖ (ρ * D))) (columnEq r eq)
    rw [← mul_kronecker_mul,Matrix.mul_one,← Matrix.mul_assoc M,e] at c
    rw [← c,Matrix.sum_mul,Matrix.sum_mul]
    refine Finset.sum_congr rfl fun t _ => ?_
    have aux := slide t
    rw [insertP pr] at aux
    simpa only [Matrix.mul_assoc] using congrArg (fun M => V t * M) aux.symm
  refine ⟨one,?_⟩
  have adj (t : T) : (R t)ᴴ * (P ⊗ₖ (1 : Sq G)) = (R t)ᴴ := by
    simpa only [conjTranspose_mul,conjTranspose_kronecker,conjTranspose_one,hp.eq]
      using congrArg Matrix.conjTranspose (pr t)
  have col (t : T) : (R t)ᴴ * ((P * U * P) ⊗ₖ (1 : Sq G)) * R t =
      (Q ⊗ₖ (1 : Sq G)) * (V t * ((U * P) ⊗ₖ (1 : Sq G)) * R t) := by
    have a : (R t)ᴴ = (Q ⊗ₖ (1 : Sq G)) * V t := by
      rw [r,conjTranspose_mul,conjTranspose_kronecker,conjTranspose_one,hq.eq,conjTranspose_conjTranspose]
    have u : ((P * U * P) ⊗ₖ (1 : Sq G)) =
        (P ⊗ₖ (1 : Sq G)) * ((U * P) ⊗ₖ (1 : Sq G)) := by
      rw [← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_assoc]
    rw [u,← Matrix.mul_assoc,adj,a]
    simp only [Matrix.mul_assoc]
  simp only [col,← Matrix.mul_sum]
  rw [Matrix.mul_assoc,one,← mul_kronecker_mul,Matrix.one_mul, Matrix.mul_assoc]

theorem reduceGroup [Nonempty G] (i₀ : E)
    (hp : P.IsHermitian) (hq : Q.IsHermitian)
    (r : ∀ t, R t = (V t)ᴴ * (Q ⊗ₖ (1 : Sq G)))
    (pr : ∀ t, (P ⊗ₖ (1 : Sq G)) * R t = R t)
    (hx : ∀ i, (X i).PosSemidef)
    (mass : ∀ i, 0 < p i) (grp : ∀ i, P * X i * P = p i • A)
    (unit : H i₀ = 1) (ph : ∀ i, (H i).PosDef)
    (eq : ∀ i, act V (X i ⊗ₖ H i) = Y i ⊗ₖ H i) :
    ∃ ρ : Sq G, ρ ≠ 0 ∧ ∀ i,
      (∑ t, V t * ((X i * P) ⊗ₖ (1 : Sq G)) * R t) * ((1 : Sq J) ⊗ₖ ρ) = (Y i * Q) ⊗ₖ ρ ∧
      (∑ t, (R t)ᴴ * ((P * X i * P) ⊗ₖ (1 : Sq G)) * R t) * ((1 : Sq J) ⊗ₖ ρ) =
        (Q * Y i * Q) ⊗ₖ ρ := by
  have pa : A.PosSemidef := by
    have pc := (hx i₀).conjTranspose_mul_mul_same P
    rw [hp.eq,grp] at pc
    simpa only [inv_smul_smul₀ (mass i₀).ne'] using pc.smul (inv_nonneg.mpr (mass i₀).le)
  let W := fun t => (CFC.sqrt A ⊗ₖ (1 : Sq G)) * R t
  let D := fun i => (p i)⁻¹ • (Q * Y i * Q)
  obtain ⟨U,read,restore⟩ := slicing W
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
  refine ⟨ρ,n,fun i => ?_⟩
  have fi := fixed i
  rw [sameScale ps n e (ph i) fi] at fi
  have hh := (ph i).isHermitian
  have comm := intertwine ps e un hh fi
  have ps' := ps.mul_mul_conjTranspose_same (H i)
  rw [hh.eq] at ps'
  obtain ⟨_,D',d⟩ := supportOnto ps (ph i) (mx _ ps' (carry ps e hh comm))
  exact afterSlide hp hq r pr (eq i) d
    (fun t => collapse hp (hx i) (grp i) pa (restore _ _ comm t) d)

end CatSepAnchor
