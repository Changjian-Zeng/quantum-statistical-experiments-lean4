import Coherence.Stationary

namespace CatSepAnchor
open Matrix
open scoped MatrixOrder ComplexOrder Kronecker

def act {I J L : Type} [Fintype I] [Fintype L]
    (U : L → Matrix J I ℂ) (M : Sq I) : Sq J :=
  ∑ l, U l * M * (U l)ᴴ

variable {G : Type} [Fintype G] [DecidableEq G]

theorem supportFrame (s : Submodule ℂ (G → ℂ)) :
    ∃ (d : ℕ) (F : Matrix G (Fin d) ℂ) (D : Matrix (Fin d) G ℂ),
      D * F = 1 ∧ LinearMap.range F.mulVecLin = s := by
  let e := (Module.finBasis ℂ s).equivFun.symm
  let f := s.subtype.comp e.toLinearMap
  have hi : Function.Injective f := Subtype.val_injective.comp e.injective
  obtain ⟨g,hg⟩ := f.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hi)
  refine ⟨_, LinearMap.toMatrix' f, LinearMap.toMatrix' g, ?_, ?_⟩
  · rw [← LinearMap.toMatrix'_comp, hg, LinearMap.toMatrix'_id]
  · change LinearMap.range (Matrix.toLin' (LinearMap.toMatrix' f)) = s
    rw [Matrix.toLin'_toMatrix']
    exact (LinearMap.range_comp_of_range_eq_top s.subtype e.range).trans s.range_subtype

omit [Fintype G] [DecidableEq G] in
theorem factorCols {A B : Type} [Fintype A] [Fintype B] [DecidableEq A]
    {X : Matrix G A ℂ} {Y : Matrix G B ℂ}
    (h : LinearMap.range X.mulVecLin ≤ LinearMap.range Y.mulVecLin) :
    ∃ C : Matrix B A ℂ, Y * C = X := by
  have hin (i : A) : X.col i ∈ LinearMap.range Y.mulVecLin :=
    h ⟨Pi.single i 1, Matrix.mulVec_single_one X i⟩
  choose c hc using fun i => LinearMap.mem_range.mp (hin i)
  refine ⟨Matrix.of fun r j => c j r, ?_⟩
  ext i j
  exact congrFun (hc j) i

theorem frameState {d : ℕ} (F : Matrix G (Fin d) ℂ) (D : Matrix (Fin d) G ℂ)
    (hdf : D * F = 1) {A : Sq G} (ha : A.PosSemidef)
    (hs : LinearMap.range F.mulVecLin = LinearMap.range A.mulVecLin) :
    (D * A * Dᴴ).PosDef ∧ F * (D * A * Dᴴ) * Fᴴ = A := by
  obtain ⟨C,hc⟩ := factorCols hs.ge
  have pe : F * D * A = A := by rw [← hc, ← Matrix.mul_assoc, Matrix.mul_assoc F D, hdf, Matrix.mul_one]
  have ep : A * (F * D)ᴴ = A := by
    simpa only [conjTranspose_mul, ha.isHermitian.eq] using congrArg Matrix.conjTranspose pe
  constructor
  · obtain ⟨B,hb⟩ := factorCols hs.le
    apply (ha.mul_mul_conjTranspose_same D).posDef_iff_isUnit.mpr
    have eq : D * A * Dᴴ * (Fᴴ * B) = 1 := by
      rw [← Matrix.mul_assoc, Matrix.mul_assoc (D * A), ← conjTranspose_mul,
        Matrix.mul_assoc D A, ep, Matrix.mul_assoc, hb, hdf]
    exact isUnit_of_mul_isUnit_left (eq.symm ▸ isUnit_one)
  · rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, pe, Matrix.mul_assoc, ← conjTranspose_mul, ep]

/-- One coordinate pair works for every row, with the chosen row sent to the identity. -/
theorem whitenedFrame {R : Type} {K : R → Sq G} (r : R)
    (hk : ∀ i, (K i).PosSemidef) (ht : ∀ i, (K i).trace = 1)
    (hs : ∀ i j, LinearMap.range (K i).mulVecLin = LinearMap.range (K j).mulVecLin) :
    ∃ (d : ℕ) (H : R → Sq (Fin d)) (E : Matrix G (Fin d) ℂ) (C : Matrix (Fin d) G ℂ),
      0 < d ∧ H r = 1 ∧ (∀ i, (H i).PosDef) ∧
      (∀ i, E * H i * Eᴴ = K i) ∧ ∀ i, C * K i * Cᴴ = H i := by
  obtain ⟨d,F,D,hdf,hf⟩ := supportFrame (LinearMap.range (K r).mulVecLin)
  let M i := D * K i * Dᴴ
  have faith (i : R) : (M i).PosDef ∧ F * M i * Fᴴ = K i :=
    frameState F D hdf (hk i) (hf.trans (hs r i))
  have hd : 0 < d := by
    by_contra! h
    have : d = 0 := Nat.eq_zero_of_le_zero h
    subst d
    have eq0 : K r = 0 := by
      rw [← (faith r).2]
      ext i j
      simp [Matrix.mul_apply]
    have ht0 := ht r
    rw [eq0, trace_zero] at ht0
    exact zero_ne_one ht0
  let B := CFC.sqrt (M r)
  have bh : Bᴴ = B := (CFC.sqrt_nonneg (M r)).posSemidef.isHermitian
  have bb : B * B = M r := CFC.sqrt_mul_sqrt_self _ (faith r).1.posSemidef.nonneg
  have bu : IsUnit B := isUnit_of_mul_isUnit_left (show IsUnit (B * B) from bb.symm ▸ (faith r).1.isUnit)
  obtain ⟨W,bw,wb⟩ := isUnit_iff_exists.mp bu
  have wu : IsUnit W := isUnit_iff_exists.mpr ⟨B,wb,bw⟩
  refine ⟨d,fun i => W * M i * Wᴴ,F * B,W * D,hd,?_,?_,?_,?_⟩
  · have t := congrArg Matrix.conjTranspose wb
    rw [conjTranspose_mul,bh,conjTranspose_one] at t
    change W * M r * Wᴴ = 1
    rw [← bb, ← Matrix.mul_assoc, wb, Matrix.one_mul, t]
  · intro i
    exact ((faith i).1.posSemidef.mul_mul_conjTranspose_same W).posDef_iff_isUnit.mpr
      ((wu.mul (faith i).1.isUnit).mul ((Matrix.isUnit_conjTranspose W).mpr wu))
  · intro i
    have t := congrArg Matrix.conjTranspose bw
    rw [conjTranspose_mul,conjTranspose_one] at t
    simp only [conjTranspose_mul, ← Matrix.mul_assoc]
    rw [Matrix.mul_assoc F B, bw, Matrix.mul_one, Matrix.mul_assoc _ Wᴴ, t, Matrix.mul_one]
    exact (faith i).2
  · intro i
    simp only [M, conjTranspose_mul, Matrix.mul_assoc]

/-- Conjugating the ancillary coordinates changes no system row. -/
theorem frameAct {I J G D L : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    [Fintype G] [Fintype D] [Fintype L]
    {X : Sq I} {Y : Sq J} {K : Sq G} {H : Sq D}
    {U : L → Matrix (J × G) (I × G) ℂ} {E : Matrix G D ℂ} {C : Matrix D G ℂ}
    (he : E * H * Eᴴ = K) (hc : C * K * Cᴴ = H)
    (eq : act U (X ⊗ₖ K) = Y ⊗ₖ K) :
    act (fun l => ((1 : Sq J) ⊗ₖ C) * U l * ((1 : Sq I) ⊗ₖ E)) (X ⊗ₖ H) = Y ⊗ₖ H := by
  have h₁ : ((1 : Sq I) ⊗ₖ E) * (X ⊗ₖ H) * ((1 : Sq I) ⊗ₖ E)ᴴ = X ⊗ₖ K := by
    rw [conjTranspose_kronecker,conjTranspose_one,← mul_kronecker_mul,← mul_kronecker_mul,
      Matrix.one_mul,Matrix.mul_one,he]
  have h₂ : ((1 : Sq J) ⊗ₖ C) * (Y ⊗ₖ K) * ((1 : Sq J) ⊗ₖ C)ᴴ = Y ⊗ₖ H := by
    rw [conjTranspose_kronecker,conjTranspose_one,← mul_kronecker_mul,← mul_kronecker_mul,
      Matrix.one_mul,Matrix.mul_one,hc]
  refine Eq.trans ?_ h₂
  rw [← eq, ← h₁]
  simp only [act,Matrix.mul_sum,Matrix.sum_mul,conjTranspose_mul, Matrix.mul_assoc]

/-- Compress a common range and whiten one faithful ancillary row.
Only the product equations are used. No normalization of the new Kraus sum is required. -/
theorem whiten {I J G L R : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    [Fintype G] [DecidableEq G] [Fintype L] {X : R → Sq I} {Y : R → Sq J}
    {K : R → Sq G} {U : L → Matrix (J × G) (I × G) ℂ} (r : R)
    (hk : ∀ i, (K i).PosSemidef) (ht : ∀ i, (K i).trace = 1)
    (hs : ∀ i j, LinearMap.range (K i).mulVecLin = LinearMap.range (K j).mulVecLin)
    (eq : ∀ i, act U (X i ⊗ₖ K i) = Y i ⊗ₖ K i) :
    ∃ (d : ℕ) (H : R → Sq (Fin d)) (V : L → Matrix (J × Fin d) (I × Fin d) ℂ),
      0 < d ∧ H r = 1 ∧ (∀ i, (H i).PosDef) ∧ ∀ i, act V (X i ⊗ₖ H i) = Y i ⊗ₖ H i := by
  obtain ⟨d,H,E,C,hd,hr,hp,he,hc⟩ := whitenedFrame r hk ht hs
  exact ⟨d,H,fun l => ((1 : Sq J) ⊗ₖ C) * U l * ((1 : Sq I) ⊗ₖ E),hd,hr,hp,
    fun i => frameAct (he i) (hc i) (eq i)⟩

end CatSepAnchor
