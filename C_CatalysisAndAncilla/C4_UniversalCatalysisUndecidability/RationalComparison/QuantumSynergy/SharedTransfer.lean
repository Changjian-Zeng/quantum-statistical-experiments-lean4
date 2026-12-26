import CatalystCenterPetz.CatalystCenterReduction
import Mathlib.Analysis.Matrix.Order

namespace QuantumSynergy
open Matrix CatalystCenterPetz
open scoped MatrixOrder ComplexOrder
section
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/- A linear section on the range extends to a generalized inverse even
   for singular G and zero-dimensional spaces. -/
private theorem innerInverse (G : Matrix κ κ ℂ) :
    ∃ V : Matrix κ κ ℂ, G * V * G = G := by
  let f := Matrix.toLin' G
  obtain ⟨g, hg⟩ := f.rangeRestrict.exists_rightInverse_of_surjective f.range_rangeRestrict
  obtain ⟨v, hv⟩ := g.exists_extend
  refine ⟨Matrix.toLin'.symm v, Matrix.toLin'.injective ?_⟩
  rw [Matrix.toLin'_mul, Matrix.toLin'_mul, LinearEquiv.apply_symm_apply]
  apply LinearMap.ext
  intro x
  change f (v (f x)) = f x
  have he : v (f x) = g (f.rangeRestrict x) := LinearMap.congr_fun hv (f.rangeRestrict x)
  rw [he]
  exact congrArg Subtype.val (LinearMap.congr_fun hg (f.rangeRestrict x))

omit [DecidableEq ι] in
private theorem projected (W : Matrix ι κ ℂ) (V : Matrix κ κ ℂ)
    (hv : (Wᴴ * W) * V * (Wᴴ * W) = Wᴴ * W) :
    W * (V * Wᴴ) * W = W := by
  let J := V * Wᴴ * W - 1
  have h : Wᴴ * W * J = 0 := by
    dsimp [J]
    rw [Matrix.mul_sub, Matrix.mul_one, Matrix.mul_assoc V,
      ← Matrix.mul_assoc (Wᴴ * W), hv, sub_self]
  have hz : W * J = 0 := by
    apply Matrix.conjTranspose_mul_self_eq_zero.mp
    rw [Matrix.conjTranspose_mul, Matrix.mul_assoc Jᴴ, ← Matrix.mul_assoc Wᴴ, h, Matrix.mul_zero]
  dsimp [J] at hz
  rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc W] at hz
  exact sub_eq_zero.mp hz

omit [DecidableEq ι] in
theorem orthogonalSection (W : Matrix ι κ ℂ) :
    ∃ K : Matrix κ ι ℂ, W * K * W = W ∧ (W * K)ᴴ * (W * K) = W * K := by
  obtain ⟨V, hv⟩ := innerInverse (Wᴴ * W)
  have hv' : (Wᴴ * W) * Vᴴ * (Wᴴ * W) = Wᴴ * W := by
    simpa only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      Matrix.mul_assoc] using congrArg Matrix.conjTranspose hv
  let K := V * Wᴴ
  have hk : (W * K)ᴴ * W = W := by
    dsimp [K]
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      Matrix.mul_assoc W Vᴴ]
    exact projected W Vᴴ hv'
  exact ⟨K, projected W V hv, by rw [← Matrix.mul_assoc, hk]⟩


end

variable {a : ℕ}
private theorem zero_psd_iff (M : Matrix (Fin a) (Fin a) ℂ) :
    CatalystCenterPetz.IsPSD M ↔ M.PosSemidef := by
  constructor
  · rintro ⟨hM, hq⟩
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨hM, fun v => ?_⟩
    rw [Complex.nonneg_iff]
    refine ⟨hq v, ?_⟩
    have he : star (star v ⬝ᵥ (M *ᵥ v)) = star v ⬝ᵥ (M *ᵥ v) := by
      calc
        _ = star (M *ᵥ v) ⬝ᵥ v := (star_dotProduct (M *ᵥ v) v).symm
        _ = (star v ᵥ* Mᴴ) ⬝ᵥ v := by rw [star_mulVec]
        _ = star v ⬝ᵥ (Mᴴ *ᵥ v) := (dotProduct_mulVec _ _ _).symm
        _ = _ := by rw [hM.eq]
    have hi := congrArg Complex.im he
    simp only [RCLike.star_def, Complex.conj_im] at hi
    linarith
  · intro hm
    exact ⟨hm.isHermitian, fun v => hm.re_dotProduct_nonneg v⟩
private theorem zero_pd_iff (M : Matrix (Fin a) (Fin a) ℂ) :
    CatalystCenterPetz.IsPD M ↔ M.PosDef := by
  constructor
  · intro hM
    have hp := (zero_psd_iff M).mp hM.isPSD
    apply Matrix.PosDef.of_dotProduct_mulVec_pos hM.1
    intro v hv
    rw [Complex.pos_iff]
    exact ⟨hM.2 v hv, (Complex.nonneg_iff.mp (hp.dotProduct_mulVec_nonneg v)).2⟩
  · intro hp
    exact ⟨hp.isHermitian, fun v hv => hp.re_dotProduct_pos hv⟩



theorem compress_shared {a h : ℕ} {X : Experiment h a}
    (hh : 0 < h) (hx : IsValidExperiment X)
    (he : ∀ i j, LinearMap.range (X i).mulVecLin = LinearMap.range (X j).mulVecLin) :
    ∃ r : ℕ, ∃ Z : Experiment h r, IsFaithfulExperiment Z ∧
      ExactConvertible X Z ∧ ExactConvertible Z X := by
  let j : Fin h := ⟨0, hh⟩
  obtain ⟨K,hk,hpr⟩ := orthogonalSection (X j)
  let P := X j * K
  have hP : IsOrthProj P := by
    have heq : Pᴴ * P = P := hpr
    have hh' : Pᴴ = P := by
      have hp' := congrArg Matrix.conjTranspose heq
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, heq] at hp'
      exact hp'.symm
    exact ⟨hh', by rwa [hh'] at heq⟩
  have hleft (i : Fin h) : P * X i = X i := by
    apply Matrix.ext_of_mulVec_single
    intro k
    let v : Fin a → ℂ := Pi.single k 1
    have hmem : X i *ᵥ v ∈ LinearMap.range (X j).mulVecLin :=
      (he i j).le ⟨v,rfl⟩
    obtain ⟨w,hw⟩ := hmem
    change X j *ᵥ w = X i *ᵥ v at hw
    change (P * X i) *ᵥ v = X i *ᵥ v
    rw [← Matrix.mulVec_mulVec,← hw,Matrix.mulVec_mulVec]
    exact congrArg (fun M => M *ᵥ w) hk
  have hright (i : Fin h) : X i * P = X i := by
    have h := congrArg Matrix.conjTranspose (hleft i)
    rwa [Matrix.conjTranspose_mul, (hx i).1.1.eq, hP.1.eq] at h
  let r := orthProjRank P hP
  let E : Matrix (Fin a) (Fin r) ℂ := orthProjRangeIsometry hP
  have hEE : Eᴴ * E = 1 ∧ E * Eᴴ = P ∧ P * E = E := orthProjRangeIsometry_props hP
  obtain ⟨hiso,hproj,hPE⟩ := hEE
  let Z : Experiment h r := fun i => Eᴴ * X i * E
  have hf (i : Fin h) : IsFaithfulState (Z i) := by
    have hps : (Z i).PosSemidef :=
      ((zero_psd_iff _).mp (hx i).1).conjTranspose_mul_mul_same E
    refine ⟨(zero_pd_iff _).mpr (hps.posDef_iff_isUnit.mpr ?_), ?_⟩
    · apply Matrix.mulVec_surjective_iff_isUnit.mp
      intro y
      have hmem : E *ᵥ y ∈ LinearMap.range (X i).mulVecLin := by
        apply (he j i).le
        refine ⟨K *ᵥ (E *ᵥ y),?_⟩
        change X j *ᵥ (K *ᵥ (E *ᵥ y)) = _
        rw [Matrix.mulVec_mulVec,Matrix.mulVec_mulVec]
        exact congrArg (fun M => M *ᵥ y) hPE
      obtain ⟨v,hv⟩ := hmem
      change X i *ᵥ v = E *ᵥ y at hv
      refine ⟨Eᴴ *ᵥ v, ?_⟩
      dsimp only [Z]
      rw [Matrix.mulVec_mulVec, Matrix.mul_assoc _ E Eᴴ, hproj,
        Matrix.mul_assoc, hright i, ← Matrix.mulVec_mulVec, hv,
        Matrix.mulVec_mulVec, hiso, Matrix.one_mulVec]
    · dsimp only [Z]
      rw [Matrix.trace_mul_cycle,hproj,hleft i,(hx i).2]
  refine ⟨r,Z,hf,⟨isometryCompressCPTP E P hP hproj (Z j) (hf j).isDensityMatrix,
    fun i => isometryCompressCPTP_apply_of_supported E P hP hproj _ _ (hleft i)⟩,
    ⟨isometryEmbedCPTP E hiso,?_⟩⟩
  intro i
  rw [isometryEmbedCPTP_apply]
  change E * (Eᴴ * X i * E) * Eᴴ = X i
  rw [← Matrix.mul_assoc E, ← Matrix.mul_assoc E, hproj, hleft i,
    Matrix.mul_assoc, hproj, hright i]



section
variable {h a b d r : ℕ} {X : Experiment h a} {Z : Experiment h r}
    {Y : Experiment h b} {K : Experiment h d}

theorem fixed_rate_precompose (hz : ExactConvertible X Z) (Y : Experiment h b)
    (K : Experiment h d) : catalyticAsymptoticRate Z Y K ≤ catalyticAsymptoticRate X Y K := by
  apply asymptoticRateOf_mono
  intro n m hf
  exact ((hz.tensorPow n).tensor (ExactConvertible.refl K)).trans hf

theorem active_rate_precompose (hz : ExactConvertible X Z) (Y : Experiment h b)
    (T : Finset (Fin h)) : subsetAsymptoticRate T Z Y ≤ subsetAsymptoticRate T X Y := by
  apply asymptoticRateOf_mono
  intro n m hf
  obtain ⟨Φ,hΦ⟩ := hz.tensorPow n
  exact SubsetExactConvertible.trans (Y := expTensorPow Z n) ⟨Φ,fun i _ => hΦ i⟩ hf

theorem source_equality_iff (hz : ExactConvertible X Z) (hw : ExactConvertible Z X)
    (i k : Fin h) : X i = X k ↔ Z i = Z k := by
  obtain ⟨Φ,hΦ⟩ := hz
  obtain ⟨Ψ,hΨ⟩ := hw
  exact ⟨fun e => by rw [← hΦ i,← hΦ k,e], fun e => by rw [← hΨ i,← hΨ k,e]⟩

end

theorem transfer_rate {h d b r : ℕ} {X : Experiment h a} {Z : Experiment h r}
    (Y : Experiment h b) (K : Experiment h d)
    (xz : ExactConvertible X Z) (zx : ExactConvertible Z X)
    (same : catalyticAsymptoticRate Z Y K = unassistedAsymptoticRate Z Y) :
    catalyticAsymptoticRate X Y K = unassistedAsymptoticRate X Y := by
  rw [le_antisymm (fixed_rate_precompose zx Y K) (fixed_rate_precompose xz Y K), same,
    unassistedAsymptoticRate_eq_univ, unassistedAsymptoticRate_eq_univ]
  exact le_antisymm (active_rate_precompose xz _ _) (active_rate_precompose zx _ _)

theorem faithful_ranges {h d : ℕ} {X : Experiment h d} (hx : IsFaithfulExperiment X)
    (i j : Fin h) : LinearMap.range (X i).mulVecLin = LinearMap.range (X j).mulVecLin := by
  have top (k : Fin h) : LinearMap.range (X k).mulVecLin = ⊤ := by
    apply LinearMap.range_eq_top.mpr
    exact Matrix.mulVec_surjective_iff_isUnit.mpr ((zero_pd_iff _).mp (hx k).1).isUnit
  rw [top, top]

end QuantumSynergy
