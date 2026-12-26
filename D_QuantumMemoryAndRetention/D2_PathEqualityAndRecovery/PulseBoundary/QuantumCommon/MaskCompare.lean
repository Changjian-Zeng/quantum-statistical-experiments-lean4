import QuantumCommon.CommonCompare

/-! A factor-two estimate for common substates in congruence coordinates.
Either diagonal may have zeros, including common zeros. A coordinate
mask selects the smaller entry and is transported back as a pair of
complementary linear operators. -/

noncomputable section
namespace QuantumCommon
open QCert Matrix
open scoped ComplexOrder
variable {I : Type} [Fintype I] [DecidableEq I] {A B V Z : Sq I} {a b : I → ℝ}

private theorem mask_split (X Y : Sq I) (hu : X + Y = 1)
    (hz : Z.PosSemidef) (ha : (A-Z).PosSemidef) (hb : (B-Z).PosSemidef) :
    let R := X*A*Xᴴ + Y*B*Yᴴ
    (R + R - Z).PosSemidef := by
  let H := X*(A-Z)*Xᴴ + Y*(B-Z)*Yᴴ
  have hp : H.PosSemidef :=
    (ha.mul_mul_conjTranspose_same X).add (hb.mul_mul_conjTranspose_same Y)
  have he : H + H + (X-Y)*Z*(X-Y)ᴴ =
      (X*A*Xᴴ + Y*B*Yᴴ) + (X*A*Xᴴ + Y*B*Yᴴ) - (X+Y)*Z*(X+Y)ᴴ := by
    simp only [H, conjTranspose_sub, conjTranspose_add, Matrix.mul_add, Matrix.add_mul,
      Matrix.mul_sub, Matrix.sub_mul]
    abel
  rw [hu, Matrix.one_mul, conjTranspose_one, Matrix.mul_one] at he
  dsimp only
  rw [← he]
  exact (hp.add hp).add (hz.mul_mul_conjTranspose_same (X-Y))

omit [DecidableEq I] in
private theorem mask_transport {X P D : Sq I} (h : X * V = V * P) :
    X * (V * D * Vᴴ) * Xᴴ = V * (P * D * Pᴴ) * Vᴴ := by
  calc
    _ = (X * V) * D * (X * V)ᴴ := by simp only [conjTranspose_mul, Matrix.mul_assoc]
    _ = _ := by rw [h]; simp only [conjTranspose_mul, Matrix.mul_assoc]

private theorem mask_decompose (hv : IsUnit V)
    (ea : A = V * diagonal (fun i => (a i : ℂ)) * Vᴴ)
    (eb : B = V * diagonal (fun i => (b i : ℂ)) * Vᴴ) :
    ∃ X Y : Sq I, X + Y = 1 ∧
      X*A*Xᴴ + Y*B*Yᴴ = V * diagonal (fun i => ((min (a i) (b i) : ℝ) : ℂ)) * Vᴴ := by
  let P := diagonal (fun i => if a i ≤ b i then (1:ℂ) else 0)
  let Q := diagonal (fun i => if a i ≤ b i then (0:ℂ) else 1)
  have hu : P + Q = 1 := by
    unfold P Q
    rw [diagonal_add, ← diagonal_one]
    congr 1
    funext i
    split <;> simp
  have he : P * diagonal (fun i => (a i : ℂ)) * Pᴴ +
      Q * diagonal (fun i => (b i : ℂ)) * Qᴴ =
        diagonal (fun i => ((min (a i) (b i) : ℝ) : ℂ)) := by
    have hp : Pᴴ = P := by
      ext i j
      by_cases hij : i = j
      · subst j
        by_cases h : a i ≤ b i <;> simp [P, h]
      · simp [P, hij, Ne.symm hij]
    have hq : Qᴴ = Q := by
      ext i j
      by_cases hij : i = j
      · subst j
        by_cases h : a i ≤ b i <;> simp [Q, h]
      · simp [Q, hij, Ne.symm hij]
    rw [hp, hq]
    unfold P Q
    rw [diagonal_mul_diagonal,
      diagonal_mul_diagonal, diagonal_mul_diagonal, diagonal_mul_diagonal, diagonal_add]
    congr 1
    funext i
    by_cases h : a i ≤ b i
    · simp [h]
    · simp [h, min_eq_right (le_of_not_ge h)]
  have hdet := V.isUnit_iff_isUnit_det.mp hv
  let X := V*P*V⁻¹
  let Y := V*Q*V⁻¹
  have hx : X*V = V*P := by
    rw [show X = V*P*V⁻¹ from rfl, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hdet,
      Matrix.mul_one]
  have hy : Y*V = V*Q := by
    rw [show Y = V*Q*V⁻¹ from rfl, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hdet,
      Matrix.mul_one]
  refine ⟨X, Y, ?_, ?_⟩
  · unfold X Y
    rw [← Matrix.add_mul, ← Matrix.mul_add, hu, Matrix.mul_one, Matrix.mul_nonsing_inv _ hdet]
  · rw [ea, eb, mask_transport hx, mask_transport hy, ← Matrix.add_mul, ← Matrix.mul_add, he]

theorem mask_positive (V : Sq I) (f : I → ℝ) (h : ∀ i, 0 ≤ f i) :
    (V * diagonal (fun i => (f i : ℂ)) * Vᴴ).PosSemidef := by
  apply PosSemidef.mul_mul_conjTranspose_same
  rw [posSemidef_diagonal_iff]
  exact fun i => Complex.nonneg_iff.mpr ⟨h i, rfl⟩

theorem mask_difference (V : Sq I) (f g : I → ℝ) (h : ∀ i, g i ≤ f i) :
    (V * diagonal (fun i => (f i : ℂ)) * Vᴴ -
      V * diagonal (fun i => (g i : ℂ)) * Vᴴ).PosSemidef := by
  rw [← Matrix.sub_mul, ← Matrix.mul_sub, diagonal_sub]
  simpa only [Complex.ofReal_sub] using
    mask_positive V (fun i => f i - g i) (fun i => sub_nonneg.mpr (h i))

theorem mask_compare (hv : IsUnit V) (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i)
    (ea : A = V * diagonal (fun i => (a i : ℂ)) * Vᴴ)
    (eb : B = V * diagonal (fun i => (b i : ℂ)) * Vᴴ) :
    let O := ∑ i, colMass V i * min (a i) (b i)
    O ≤ sSup (commonTraces A B) ∧ sSup (commonTraces A B) ≤ 2 * O := by
  let u := fun i => min (a i) (b i)
  let M := V * diagonal (fun i => (u i : ℂ)) * Vᴴ
  have hm : M.PosSemidef := mask_positive V u (fun i => le_min (ha i) (hb i))
  have hmA : (A-M).PosSemidef := by
    rw [ea]
    exact mask_difference V a u (fun i => min_le_left _ _)
  have hmB : (B-M).PosSemidef := by
    rw [eb]
    exact mask_difference V b u (fun i => min_le_right _ _)
  have hmem : M.trace.re ∈ commonTraces A B := ⟨M, hm, hmA, hmB, rfl⟩
  obtain ⟨X, Y, hxy, hsplit⟩ := mask_decompose hv ea eb
  have hup : 2 * M.trace.re ∈ upperBounds (commonTraces A B) := by
    rintro _ ⟨Z, hz, hzA, hzB, rfl⟩
    have hp : (M + M - Z).PosSemidef := by
      have hp := mask_split X Y hxy hz hzA hzB
      dsimp only at hp
      rw [hsplit] at hp
      exact hp
    have ht := (Complex.nonneg_iff.mp hp.trace_nonneg).1
    rwa [trace_sub, trace_add, Complex.sub_re, Complex.add_re, ← two_mul, sub_nonneg] at ht
  change (∑ i, colMass V i * u i) ≤ sSup (commonTraces A B) ∧
    sSup (commonTraces A B) ≤ 2 * (∑ i, colMass V i * u i)
  have he : M.trace.re = ∑ i, colMass V i * u i := trace_congruence V u
  rw [← he]
  exact ⟨le_csSup ⟨_,hup⟩ hmem, csSup_le ⟨_,hmem⟩ hup⟩

end QuantumCommon
