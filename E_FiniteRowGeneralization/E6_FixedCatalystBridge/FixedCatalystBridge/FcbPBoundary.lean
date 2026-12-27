import FcbPGap

namespace FixedCatalystBridge
open Matrix QuantumCommon QCert BlockDiagMemory CatalyticStructure
open scoped Kronecker ComplexOrder MatrixOrder

variable {I D : Type} [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D] [Nonempty D]
    {x : Fin 3 → I → ℂ} {y : Fin 3 → D → ℂ} {ζ : ℂ}

theorem phase_boundary
    (hx : ∀ i, star (x i) ⬝ᵥ x i = 1) (hy : ∀ i, star (y i) ⬝ᵥ y i = 1)
    (h01 : star (x 0) ⬝ᵥ x 1 = 1/2) (h02 : star (x 0) ⬝ᵥ x 2 = 1/2)
    (h12 : star (x 1) ⬝ᵥ x 2 = 1/2) (k01 : star (y 0) ⬝ᵥ y 1 = 1/2)
    (k02 : star (y 0) ⬝ᵥ y 2 = 1/2) (k12 : star (y 1) ⬝ᵥ y 2 = ζ/2) (n : ℕ) :
    plainBlocks (fun i => vecProj (x i)) (fun i => vecProj (y i)) n n ↔ ζ^n = 1 := by
  rw [ray_blocks_iff hx hy]
  constructor
  · rintro ⟨E,_,a,ha,hg⟩
    have h : ((1/2:ℂ)^n) ≠ 0 := pow_ne_zero _ (by norm_num)
    have h1 := hg 0 1
    have h2 := hg 0 2
    rw [k01,h01] at h1
    rw [k02,h02] at h2
    have e1 := ray_align (ha 0) (ha 1) (mul_left_cancel₀ h (h1.trans (mul_one _).symm))
    have e2 := ray_align (ha 0) (ha 2) (mul_left_cancel₀ h (h2.trans (mul_one _).symm))
    have h3 := hg 1 2
    rw [k12,h12,← e1,← e2,ha,mul_one,div_pow,div_pow,one_pow] at h3
    exact (div_left_inj₀ (pow_ne_zero n (by norm_num : (2:ℂ) ≠ 0))).mp h3
  intro hz
  have h2 : (star (y 1) ⬝ᵥ y 2)^n = (star (x 1) ⬝ᵥ x 2)^n := by
    rw [k12,h12,div_pow,div_pow,hz,one_pow]
  have h (i j : Fin 3) (hi : i ≤ j) :
      (star (y i) ⬝ᵥ y j)^n = (star (x i) ⬝ᵥ x j)^n := by
    fin_cases i <;> fin_cases j
    · rw [hy,hx]
    · exact congrArg (· ^ n) (k01.trans h01.symm)
    · exact congrArg (· ^ n) (k02.trans h02.symm)
    · exact (by decide : ¬ (1 : Fin 3) ≤ 0) hi |>.elim
    · rw [hy,hx]
    · exact h2
    · exact (by decide : ¬ (2 : Fin 3) ≤ 0) hi |>.elim
    · exact (by decide : ¬ (2 : Fin 3) ≤ 1) hi |>.elim
    rw [hy,hx]
  let a : Fin 3 → Unit → ℂ := fun _ _ => 1
  have ha (i j : Fin 3) : star (a i) ⬝ᵥ a j = 1 := by simp [a,dotProduct]
  refine ⟨_,_,a,fun i => ha i i,fun i j => ?_⟩
  rw [ha i j,mul_one]
  rcases le_total i j with h'|h'
  · exact h i j h'
  rw [star_dotProduct (y i),star_dotProduct (x i),← star_pow,← star_pow,h j i h']

omit [Nonempty D] in
theorem phase_upper
    (h01 : star (x 0) ⬝ᵥ x 1 = 1/2) (k01 : star (y 0) ⬝ᵥ y 1 = 1/2) {n m : ℕ}
    (h : plainBlocks (fun i => vecProj (x i)) (fun i => vecProj (y i)) n m) :
    m ≤ n := by
  obtain ⟨Φ,e⟩ := h
  have he := rootFidelity_cptp_mono Φ
    (tensorPowerMat_posSemidef (vecProj_posSemidef (x 0)) n)
    (tensorPowerMat_posSemidef (vecProj_posSemidef (x 1)) n)
  dsimp only at e
  rw [e,e,mean_fid_power (vecProj_posSemidef _) (vecProj_posSemidef _),
    mean_fid_power (vecProj_posSemidef _) (vecProj_posSemidef _),rootFidelity_vecProj,
    rootFidelity_vecProj,h01,k01,norm_div,norm_one,Complex.norm_ofNat] at he
  by_contra! hn
  exact (pow_right_strictAnti₀ (by norm_num : (0:ℝ) < 1/2) (by norm_num) hn).not_ge he

theorem phase_plain
    (hx : ∀ i, star (x i) ⬝ᵥ x i = 1) (hy : ∀ i, star (y i) ⬝ᵥ y i = 1)
    (h01 : star (x 0) ⬝ᵥ x 1 = 1/2) (h02 : star (x 0) ⬝ᵥ x 2 = 1/2)
    (h12 : star (x 1) ⬝ᵥ x 2 = 1/2) (k01 : star (y 0) ⬝ᵥ y 1 = 1/2)
    (k02 : star (y 0) ⬝ᵥ y 2 = 1/2) (k12 : star (y 1) ⬝ᵥ y 2 = ζ/2)
    (hz : ‖ζ‖ = 1) (n m : ℕ) :
    plainBlocks (fun i => vecProj (x i)) (fun i => vecProj (y i)) n m ↔
      m < n ∨ m = n ∧ ζ ^ n = 1 := by
  have h := phase_boundary hx hy h01 h02 h12 k01 k02 k12 n
  constructor
  · intro hp
    rcases (phase_upper h01 k01 hp).lt_or_eq with hlt|rfl
    · exact Or.inl hlt
    exact Or.inr ⟨rfl,h.mp hp⟩
  rintro (hlt|⟨rfl,he⟩)
  · exact phase_strict hx hy (phase_norm h01 h02 h12 norm_one)
      (phase_norm k01 k02 k12 hz) hlt
  exact h.mpr he

end FixedCatalystBridge

