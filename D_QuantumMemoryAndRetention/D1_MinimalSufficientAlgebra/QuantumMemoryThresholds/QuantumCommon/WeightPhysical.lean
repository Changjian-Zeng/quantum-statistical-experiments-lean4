import QuantumCommon.WeightProfile
import QuantumCommon.OrbitPhysical
import QuantumCommon.OrbitEntries

/-! Physical branches and the spectral weights of a faithful diagonal input. -/
namespace QuantumCommon
open Matrix
open scoped ComplexOrder MatrixOrder

variable {ι : Type} [Fintype ι] {p : ι → ℝ} {Q : Matrix ι ι ℂ} {R : ℝ}

/-- In positive dimension each diagonal entry is in the support. -/
theorem weight_max_exists_ge_one [Nonempty ι] (hp : ∀ i, 0 < p i) (hq : Q.PosDef) :
    ∃ R, maximalRatio p Q R ∧ 1 ≤ R := by
  classical
  let s := Finset.univ.filter (fun z : ι × ι => Q z.1 z.2 ≠ 0)
  obtain ⟨a⟩ := ‹Nonempty ι›
  have ha : (a,a) ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq.diag_pos.ne'⟩
  obtain ⟨⟨i,j⟩,hij,hmax⟩ := Finset.exists_max_image s
    (fun z : ι × ι => p z.1 / p z.2) ⟨_,ha⟩
  refine ⟨p i / p j, ⟨⟨i,j,(Finset.mem_filter.mp hij).2,rfl⟩, ?_⟩, ?_⟩
  · exact fun u v huv => hmax (u,v) (Finset.mem_filter.mpr ⟨Finset.mem_univ _,huv⟩)
  · simpa only [div_self (hp a).ne'] using hmax (a,a) ha

theorem weight_max_exists [Nonempty ι] (hp : ∀ i, 0 < p i) (hq : Q.PosDef) :
    ∃ R, maximalRatio p Q R :=
  (weight_max_exists_ge_one hp hq).imp fun _ h => h.1

variable [DecidableEq ι]

/-- If no supported ratio exceeded one, symmetry of the support would
force the diagonal input to be constant across every supported pair. -/
theorem weight_max_gt_one (hp : ∀ i, 0 < p i) (hq : Q.PosDef)
    (hm : maximalRatio p Q R)
    (hne : diagonal (fun i => (p i : ℂ)) * Q ≠ Q * diagonal (fun i => (p i : ℂ))) :
    1 < R := by
  by_contra! h
  apply hne
  ext i j
  rw [diagonal_mul, mul_diagonal]
  by_cases hij : Q i j = 0
  · simp [hij]
  have hji : Q j i ≠ 0 := by
    rw [← hq.isHermitian.eq, conjTranspose_apply]
    exact star_ne_zero.mpr hij
  have he : p i = p j := le_antisymm
    ((div_le_one (hp j)).mp ((hm.2 i j hij).trans h))
    ((div_le_one (hp i)).mp ((hm.2 j i hji).trans h))
  rw [he, mul_comm]

/-- Extract all supported frequencies for the original branches, without
assuming a simple spectrum or nondegenerate ratios. -/
theorem rankExact_weight {σ : Type} {k : ℕ} (X : σ → Matrix ι ι ℂ) (a b : σ)
    (hp : ∀ i, 0 < p i) (ha : X a = diagonal (fun i => (p i : ℂ)))
    (h : RankExact k X X) :
    ∃ m, ∃ L : Fin m → Matrix ι ι ℂ, (∑ j, L j * (L j)ᴴ = 1) ∧
      (∀ j, (L j).rank ≤ k) ∧ ∀ j t,
        L j * weightMask p (X b * (X a)⁻¹) t = weightMask p (X b * (X a)⁻¹) t * L j := by
  have hpa : (X a).PosDef := by
    rw [ha]
    exact Matrix.PosDef.diagonal fun i => Complex.pos_iff.mpr ⟨hp i,rfl⟩
  obtain ⟨m,L,hu,hr,hc⟩ := rankExact_orbit X a hpa h
  refine ⟨m,L,hu,hr,?_⟩
  intro j t
  let A := X b * (X a)⁻¹
  let M := fun s : ℕ => (X a)^s * A * ((X a)⁻¹)^s
  let c := fun i l => ((p i / p l : ℝ) : ℂ)
  have hm (s : ℕ) (i l : ι) : M s i l = c i l ^ s * A i l := by
    unfold M c
    rw [ha, orbit_diag_inv _ (fun u => Complex.ofReal_ne_zero.mpr (hp u).ne'),
      diagonal_pow, diagonal_pow, mul_diagonal, diagonal_mul, Complex.ofReal_div,
      div_eq_mul_inv, mul_pow]
    simp only [Pi.pow_apply]
    ring
  have he := orbit_frequency_commute c (t : ℂ) M hm (fun s => (hc j b s).symm)
  simpa only [c, Complex.ofReal_inj, A, weightMask] using he

/-- Nonzero column scaling does not change the range of any weight mask. -/
theorem weight_scale_range (hp : ∀ i, 0 < p i) (Q : Matrix ι ι ℂ) (R : ℝ) :
    let A := Q * (diagonal (fun i => (p i : ℂ)))⁻¹
    LinearMap.range (weightMask p A R).mulVecLin =
      LinearMap.range (weightMask p Q R).mulVecLin := by
  let D := diagonal (fun i => (p i : ℂ))
  have hi : D⁻¹ = diagonal (fun i => (p i : ℂ)⁻¹) :=
    orbit_diag_inv _ (fun u => Complex.ofReal_ne_zero.mpr (hp u).ne')
  have hd : D⁻¹ * D = 1 := by
    have hu : D.PosDef := Matrix.PosDef.diagonal fun i => Complex.pos_iff.mpr ⟨hp i,rfl⟩
    exact Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hu.isUnit)
  have he : weightMask p (Q * D⁻¹) R = weightMask p Q R * D⁻¹ := by
    ext i j
    simp only [hi, weightMask, Matrix.of_apply, mul_diagonal]
    split <;> simp
  dsimp only
  change LinearMap.range (weightMask p (Q * D⁻¹) R).mulVecLin = _
  rw [he]
  apply le_antisymm
  · rintro _ ⟨v,rfl⟩
    exact ⟨D⁻¹ *ᵥ v, by rw [mulVecLin_apply, mulVecLin_apply, mulVec_mulVec]⟩
  · rintro _ ⟨v,rfl⟩
    exact ⟨D *ᵥ v, by rw [mulVecLin_apply, mulVecLin_apply, mulVec_mulVec, Matrix.mul_assoc,
      hd, Matrix.mul_one]⟩

/-- Passing to the physical right quotient multiplies the image of a
homogeneous vector by a nonzero scalar and preserves its support. -/
theorem weight_scale {n : ℕ} {r : ℝ} (hp : ∀ i, 0 < p i) (hm : maximalRatio p Q R)
    (hprof : weightProfile n r p Q (weightMask p Q R)) :
    let A := Q * (diagonal (fun i => (p i : ℂ)))⁻¹
    maximalRatio p A R ∧ weightProfile n r p A (weightMask p A R) := by
  let D := diagonal (fun i => (p i : ℂ))
  have hi : D⁻¹ = diagonal (fun i => (p i : ℂ)⁻¹) :=
    orbit_diag_inv _ (fun u => Complex.ofReal_ne_zero.mpr (hp u).ne')
  have he (i j : ι) : (Q * D⁻¹) i j ≠ 0 ↔ Q i j ≠ 0 := by
    rw [hi, mul_diagonal]
    exact ⟨fun h hq => h (by rw [hq,zero_mul]),
      fun h => mul_ne_zero h (inv_ne_zero (Complex.ofReal_ne_zero.mpr (hp j).ne'))⟩
  constructor
  · obtain ⟨⟨i,j,hij,hr⟩,hmax⟩ := hm
    exact ⟨⟨i,j,(he i j).mpr hij,hr⟩, fun u w h => hmax u w ((he u w).mp h)⟩
  · intro v hv hn s hs k hk
    rw [weight_scale_range hp Q R] at hv
    obtain ⟨i,hi',hvi⟩ := hprof v hv hn s hs k hk
    obtain ⟨j,hj⟩ := Function.ne_iff.mp hn
    have hsn : (s : ℂ) ≠ 0 := by
      rw [← hs j hj]
      exact Complex.ofReal_ne_zero.mpr (hp j).ne'
    have hh : D⁻¹ *ᵥ v = (s : ℂ)⁻¹ • v := by
      rw [hi]
      funext z
      rw [Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul]
      by_cases hz : v z = 0
      · rw [hz, mul_zero, mul_zero]
      · rw [hs z hz]
    refine ⟨i,hi',?_⟩
    change ((Q * D⁻¹) *ᵥ v) i ≠ 0
    rw [← Matrix.mulVec_mulVec, hh, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
    exact mul_ne_zero (inv_ne_zero hsn) hvi

end QuantumCommon
