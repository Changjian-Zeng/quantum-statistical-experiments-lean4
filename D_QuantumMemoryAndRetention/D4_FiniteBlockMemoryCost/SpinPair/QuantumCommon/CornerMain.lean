import QuantumCommon.CornerFamily
import QuantumCommon.CornerMask
import QuantumCommon.CornerScalar

noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped ComplexOrder MatrixOrder

open CatalystCenterPetz
variable {N k : ℕ} {σ : Type} {d : Fin N → ℝ}
    {X : σ → Matrix (Fin N) (Fin N) ℂ} {E A B : Matrix (Fin N) (Fin N) ℂ}
/-- Use one family of branches for all rows and all spectral ratios. -/
theorem common_ratio_branches (hd : ∀ i, 0 < d i)
    (a : σ) (ha : X a = diagonal (fun i => (d i : ℂ)))
    (h : RankExact k X X) :
    ∃ m, ∃ L : Fin m → Matrix (Fin N) (Fin N) ℂ, (∑ j, L j * (L j)ᴴ = 1) ∧
      (∀ j, (L j).rank ≤ k) ∧ ∀ j, maskCentral d X (L j) := by
  have hpa : (X a).PosDef := by
    rw [ha]
    exact Matrix.PosDef.diagonal fun i => Complex.pos_iff.mpr ⟨hd i,rfl⟩
  obtain ⟨m,L,hu,hr,hc⟩ := rankExact_orbit X a hpa h
  refine ⟨m,L,hu,hr,?_⟩
  intro j b t
  let Z := X b * (X a)⁻¹
  let M := fun s : ℕ => (X a)^s * Z * ((X a)⁻¹)^s
  let c := fun i l => ((d i / d l : ℝ) : ℂ)
  have hm (s : ℕ) (i l : Fin N) : M s i l = c i l ^ s * Z i l := by
    unfold M c
    rw [ha, orbit_diag_inv _ (fun u => Complex.ofReal_ne_zero.mpr (hd u).ne'),
      diagonal_pow, diagonal_pow, mul_diagonal, diagonal_mul, Complex.ofReal_div,
      div_eq_mul_inv, mul_pow]
    simp only [Pi.pow_apply]
    ring
  have he := orbit_frequency_commute c (t : ℂ) M hm (fun s => (hc j b s).symm)
  simpa only [c, Complex.ofReal_inj, Z, weightMask,ha] using he

theorem corner_hit {τ : Type} [Fintype τ] (L : τ → Matrix (Fin N) (Fin N) ℂ)
    (hu : ∑ j, L j * (L j)ᴴ = 1) (he : E * E = E) (hne : E ≠ 0) :
    ∃ j, E * (L j * (L j)ᴴ) * E ≠ 0 := by
  by_contra! h
  apply hne
  calc
    E = E * (∑ j, L j * (L j)ᴴ) * E := by rw [hu,mul_one,he]
    _ = 0 := by rw [Matrix.mul_sum,Matrix.sum_mul];exact Finset.sum_eq_zero (fun j _ => h j)

theorem maskCentral.sliced (h : maskCentral d X A) (hd : ∀ i, 0 < d i)
    (t : ℝ) : maskCentral d X (weightMask d A t) := by
  intro i r
  by_cases hr : 0 < r
  · exact corner_mask_commute hd hr (corner_mask_shift hd _ r) (h i r) t
  · have hz (B : Matrix (Fin N) (Fin N) ℂ) : weightMask d B r = 0 := by
      ext u v
      simp [weightMask,show d u / d v ≠ r from fun he => hr (he ▸ div_pos (hd u) (hd v))]
    rw [hz,zero_mul,mul_zero]

theorem corner_return (hd : ∀ i, 0 < d i) (hx : ∀ i, (X i).IsHermitian)
    (a : σ) (ha : X a = diagonal (fun i => (d i : ℂ)))
    (he : IsMinProjIn (rowComm X) E) (hc : maskCentral d X A)
    (hl : E * A = A) (hr : A * E = A) : A ∈ rowComm X := by
  have iffA := fun {Z} => rowComm_iff_maskCentral (A := Z) (X := X) hd a ha
  refine iffA.mpr ⟨corner_mask_one hd ?_,hc⟩
  intro t ht
  have hm := hc.sliced hd t
  have hm' := hm.adjoint hd hx
  obtain ⟨hl',hr'⟩ := corner_mask_support hd (iffA.mp he.1.1).1 hl hr t
  obtain ⟨h1,h2⟩ := corner_mask_gram hd A t
  exact corner_ratio_one (rowComm_subalg hx) he hd ht hl' hr' (corner_mask_shift hd A t)
    (iffA.mpr ⟨h2,hm'.mul hm⟩) (iffA.mpr ⟨h1,hm.mul hm'⟩)

theorem diagonal_minimal_bound (hd : ∀ i, 0 < d i) (hx : ∀ i, (X i).IsHermitian)
    (a : σ) (ha : X a = diagonal (fun i => (d i : ℂ)))
    (h : RankExact k X X) (he : IsMinProjIn (rowComm X) E) : E.rank ≤ k := by
  obtain ⟨m,L,hu,hr,hc⟩ := common_ratio_branches hd a ha h
  have e2 := he.1.2.2
  obtain ⟨j,hj⟩ := corner_hit L hu e2 he.2.1
  have hE := ((rowComm_iff_maskCentral (X := X) hd a ha).mp he.1.1).2
  have hZ := (hE.mul ((hc j).mul ((hc j).adjoint hd hx))).mul hE
  apply le_trans (corner_rank_le (rowComm_subalg hx) he _ hj) (hr j)
  exact corner_return hd hx a ha he hZ
    (by simp only [← mul_assoc,e2]) (by simp only [mul_assoc,e2])

end QuantumCommon
