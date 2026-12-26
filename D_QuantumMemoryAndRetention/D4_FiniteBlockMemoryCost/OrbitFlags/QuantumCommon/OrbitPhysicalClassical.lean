import QuantumCommon.OrbitPhysicalNormalize

namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped ComplexOrder MatrixOrder
variable {ι : Type} [Fintype ι] [DecidableEq ι]


/-- On a nonzero input space, at least one Kraus matrix of a
trace-preserving map must have positive rank. -/
theorem rankExact_one_le {ο σ : Type} [Fintype ο] [DecidableEq ο] [Nonempty ι]
    {k : ℕ} {X : σ → Matrix ι ι ℂ} {Y : σ → Matrix ο ο ℂ} (h : RankExact k X Y) :
    1 ≤ k := by
  obtain ⟨Φ, hr, _⟩ := h
  by_contra hk
  have hz (t : Fin Φ.krausLen) : Φ.kraus t = 0 := by
    have hr0 : (Φ.kraus t).rank = 0 := Nat.eq_zero_of_le_zero ((hr t).trans (by omega))
    have he : LinearMap.range (Φ.kraus t).mulVecLin = ⊥ := Submodule.finrank_eq_zero.mp hr0
    apply Matrix.ext_of_mulVec_single
    intro i
    rw [Matrix.zero_mulVec]
    have hm : Φ.kraus t *ᵥ Pi.single i 1 ∈ LinearMap.range (Φ.kraus t).mulVecLin := ⟨_,rfl⟩
    rwa [he, Submodule.mem_bot] at hm
  apply zero_ne_one (α := Matrix ι ι ℂ)
  simpa only [hz, Matrix.mul_zero, Finset.sum_const_zero] using Φ.trace_preserving

/-- Repeated eigenvalues are allowed. A slice selects all coordinates
with the same eigenvalue, so every commuting matrix preserves it. -/
private theorem orbit_slices {A B : Matrix ι ι ℂ} (ha : A.IsHermitian)
    (hc : A * B = B * A) :
    ∃ (P : ι → Matrix ι ι ℂ) (d : ι → ℝ),
      (∀ x : ι → ℂ, x ≠ 0 → ∃ i, P i *ᵥ x ≠ 0) ∧
      (∀ i, P i * A = (d i : ℂ) • P i) ∧ ∀ i, P i * B = B * P i := by
  classical
  let V := ha.eigenvectorUnitary.val
  let d := ha.eigenvalues
  let a := fun i => (d i : ℂ)
  let f := fun i j => if a j = a i then (1 : ℂ) else 0
  let P := fun i => V * diagonal (f i) * Vᴴ
  have hv : Vᴴ * V = 1 := ha.eigenvectorUnitary.property.1
  have hv' : V * Vᴴ = 1 := ha.eigenvectorUnitary.property.2
  have hd : A = V * diagonal a * Vᴴ := ha.spectral_theorem
  have hvA : Vᴴ * A = diagonal a * Vᴴ := by
    refine (congrArg (fun M => Vᴴ * M) hd).trans ?_
    simp only [← Matrix.mul_assoc, hv, Matrix.one_mul]
  have hAv : A * V = V * diagonal a := by
    refine (congrArg (fun M => M * V) hd).trans ?_
    simp only [Matrix.mul_assoc, hv, Matrix.mul_one]
  refine ⟨P,d,?_,?_,?_⟩
  · intro x hx
    have hn : Vᴴ *ᵥ x ≠ 0 := by
      intro he
      apply hx
      simpa only [mulVec_mulVec, hv', one_mulVec, mulVec_zero] using
        congrArg (fun y => V *ᵥ y) he
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hn
    refine ⟨i, fun he => hi ?_⟩
    have ee := congrArg (fun y => (Vᴴ *ᵥ y) i) he
    simpa only [P, ← mulVec_mulVec, mulVec_mulVec _ Vᴴ V, hv, one_mulVec, mulVec_diagonal,
      f, ite_true, one_mul, mulVec_zero] using ee
  · intro i
    have hm : diagonal (f i) * diagonal a = a i • diagonal (f i) := by
      ext j k
      by_cases he : j = k
      · subst k
        by_cases hj : a j = a i <;> simp [f, hj]
      · simp [he]
    change P i * A = a i • P i
    unfold P
    rw [Matrix.mul_assoc _ Vᴴ A, hvA, ← Matrix.mul_assoc _ _ Vᴴ,
      Matrix.mul_assoc V, hm, Matrix.mul_smul, Matrix.smul_mul]
  · intro i
    let W := Vᴴ * B * V
    have hw : diagonal a * W = W * diagonal a := by
      unfold W
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← hvA, Matrix.mul_assoc _ A B, hc,
        ← Matrix.mul_assoc, Matrix.mul_assoc _ A V, hAv, ← Matrix.mul_assoc]
    have hf : diagonal (f i) * W = W * diagonal (f i) := by
      ext j k
      rw [Matrix.diagonal_mul, Matrix.mul_diagonal]
      by_cases hj : W j k = 0
      · simp [hj]
      have hh := congrArg (fun M => M j k) hw
      simp only [Matrix.diagonal_mul, Matrix.mul_diagonal] at hh
      have he : a j = a k := mul_right_cancel₀ hj (hh.trans (mul_comm _ _))
      simp only [f, he, mul_comm]
    have hl : W * Vᴴ = Vᴴ * B := by
      unfold W
      rw [Matrix.mul_assoc, hv', Matrix.mul_one]
    have hr : V * W = B * V := by
      unfold W
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hv', Matrix.one_mul]
    calc
      P i * B = V * (diagonal (f i) * W) * Vᴴ := by
        rw [Matrix.mul_assoc V _ Vᴴ, Matrix.mul_assoc _ W, hl]
        simp only [P, Matrix.mul_assoc]
      _ = B * P i := by
        rw [hf, ← Matrix.mul_assoc V W, hr]
        simp only [P, Matrix.mul_assoc]

private theorem orbit_slice_commute {A C : Matrix ι ι ℂ} {d : ℝ}
    (ha : A.IsHermitian) (hc : C * A = (d : ℂ) • C) (i : ι) :
    (Cᴴ * single i i 1 * C) * A = A * (Cᴴ * single i i 1 * C) := by
  have hh : A * Cᴴ = (d : ℂ) • Cᴴ := by
    simpa only [conjTranspose_mul, ha.eq, conjTranspose_smul, Complex.star_def,
      Complex.conj_ofReal] using congrArg Matrix.conjTranspose hc
  rw [Matrix.mul_assoc _ C, hc, Matrix.mul_smul, ← Matrix.mul_assoc,
      ← Matrix.mul_assoc, hh, Matrix.smul_mul, Matrix.smul_mul]

/-- A pair of commuting Hermitian inputs can be preserved by a single
channel with rank-one branches, in arbitrary finite dimension. -/
theorem rankExact_commuting_pair (X : Fin 2 → Matrix ι ι ℂ)
    (hx : ∀ i, (X i).IsHermitian) (hc : X 0 * X 1 = X 1 * X 0) :
    RankExact 1 X X := by
  obtain ⟨P,d,hp,hpa,hpb⟩ := orbit_slices (hx 0) hc
  obtain ⟨Q,e,hq,hqb,_⟩ := orbit_slices (hx 1) hc.symm
  let C := fun a b => Q b * P a
  let K := fun t : ι × ι × ι =>
    (C t.1 t.2.1)ᴴ * single t.2.2 t.2.2 1 * C t.1 t.2.1
  apply rankExact_normalize X K _ _ hx
  · rintro ⟨a,b,i⟩ j
    fin_cases j
    · apply orbit_slice_commute (d := d a) (hx 0)
      unfold C
      rw [Matrix.mul_assoc, hpa, Matrix.mul_smul]
    · apply orbit_slice_commute (d := e b) (hx 1)
      unfold C
      rw [Matrix.mul_assoc, hpb, ← Matrix.mul_assoc, hqb, Matrix.smul_mul]
  · intro x hx'
    obtain ⟨a,ha⟩ := hp x hx'
    obtain ⟨b,hb⟩ := hq _ ha
    rw [mulVec_mulVec] at hb
    by_contra! hn
    apply hb
    apply (Matrix.conjTranspose_mul_self_mulVec_eq_zero (C a b) x).mp
    have h : ∑ i, K (a,b,i) *ᵥ x = 0 := Finset.sum_eq_zero fun _ _ => hn _
    simpa only [K, ← Matrix.sum_mulVec, ← Matrix.sum_mul, ← Matrix.mul_sum,
      Matrix.sum_single_one, Matrix.mul_one] using h
  · rintro ⟨a,b,i⟩
    refine (memory_factor_rank _ (single i i (1 : ℂ)) _).trans ?_
    have h : single i i (1 : ℂ) = single i () (1 : ℂ) * single () i (1 : ℂ) := by simp
    rw [h]
    exact (rank_mul_le_left _ _).trans (by simpa using rank_le_card_width (single i () (1 : ℂ)))

theorem commuting_power_memory_iff [Nonempty ι] {n k : ℕ}
    (X : Fin 2 → Matrix ι ι ℂ) (hx : ∀ i, (X i).IsHermitian)
    (hc : X 0 * X 1 = X 1 * X 0) :
    ViaMemory k (fun i => tensorPowerMat (X i) n) (fun i => tensorPowerMat (X i) n) ↔
      1 ≤ k := by
  constructor
  · intro h
    exact rankExact_one_le ((memory_rank_iff _ _ _).mp h)
  · intro hk
    apply memory_mono hk
    apply (memory_rank_iff _ _ _).mpr
    apply rankExact_commuting_pair _ (fun i => tensorPowerMat_isHermitian (hx i) n)
    rw [tensorPowerMat_mul, tensorPowerMat_mul, hc]

end QuantumCommon
