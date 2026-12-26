import QuantumSpectral.TracePacking

/-! An explicit finite order net for a uniformly bounded positive family.
The centers are labels of the original family. -/
namespace QuantumSpectral
open Matrix Module
open scoped MatrixOrder ComplexOrder Matrix.Norms.Frobenius

private theorem separated_net {K E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (A : K → E) {R r : ℝ} (hR : 0 < R) (hr : 0 < r)
    (hu : ∀ i, ‖A i‖ ≤ R) :
    ∃ s : Finset K, (s.card : ℝ) ≤ (1 + 2 * R / r)^finrank ℝ E ∧
      ∀ y, ∃ x ∈ s, ‖A y - A x‖ ≤ r := by
  classical
  let sep (s : Finset K) := ∀ x ∈ s, ∀ y ∈ s, x ≠ y → r < ‖A x - A y‖
  have cap (s) (hs : sep s) : (s.card : ℝ) ≤ (1 + 2 * R / r)^finrank ℝ E := by
    let e : Fin s.card ≃ ↥s := s.equivFin.symm
    apply packing_estimate hR hr (fun i => A (e i)) (fun i => hu _)
    intro i j ne
    exact hs _ (e i).property _ (e j).property fun he => ne (e.injective (Subtype.ext he))
  by_contra! bad
  have many (n : ℕ) : ∃ s : Finset K, s.card = n ∧ sep s := by
    induction n with
    | zero => exact ⟨∅, rfl, by simp [sep]⟩
    | succ n ih =>
      obtain ⟨s, card, hs⟩ := ih
      obtain ⟨x, hx⟩ := bad s (cap s hs)
      have ne : x ∉ s := fun h => hr.not_ge (by simpa using (hx x h).le)
      refine ⟨insert x s, by rw [Finset.card_insert_of_notMem ne, card], ?_⟩
      intro i hi j hj ij
      rcases Finset.mem_insert.mp hi with rfl|hi'
      · exact hx _ ((Finset.mem_insert.mp hj).resolve_left (Ne.symm ij))
      rcases Finset.mem_insert.mp hj with rfl|hj'
      · rw [norm_sub_rev]
        exact hx _ hi'
      exact hs _ hi' _ hj' ij
  obtain ⟨n, hn⟩ := exists_nat_gt ((1 + 2 * R / r)^finrank ℝ E)
  obtain ⟨s, card, hs⟩ := many n
  exact hn.not_ge (by rw [← card]; exact cap s hs)

def herm (m : ℕ) : Submodule ℝ (Space m) where
  carrier := {X | X.IsHermitian}
  zero_mem' := by show (0 : Space m).IsHermitian; simp
  add_mem' := fun hx hy => Matrix.IsHermitian.add hx hy
  smul_mem' := by
    intro c X hx
    change X.IsHermitian at hx
    change (c • X)ᴴ = c • X
    rw [conjTranspose_smul, star_trivial, hx.eq]

theorem herm_dim (m : ℕ) : finrank ℝ (herm m) ≤ m^2 := by
  let f : (herm m × herm m) →ₗ[ℝ] Space m := {
    toFun := fun x => x.1.val + Complex.I • x.2.val
    map_add' := by
      intro x y
      simp only [Prod.fst_add, Prod.snd_add, Submodule.coe_add, smul_add]
      abel
    map_smul' := by
      intro c x
      simp only [Prod.smul_fst, Prod.smul_snd, Submodule.coe_smul_of_tower,
        RingHom.id_apply, smul_add]
      rw [smul_comm Complex.I c] }
  have inj : Function.Injective f := by
    apply (injective_iff_map_eq_zero f).mpr
    intro x e
    have hx : x.1.val.IsHermitian := x.1.property
    have hy : x.2.val.IsHermitian := x.2.property
    change x.1.val + Complex.I • x.2.val = 0 at e
    have e' := congrArg Matrix.conjTranspose e
    rw [conjTranspose_add, conjTranspose_smul, RCLike.star_def, Complex.conj_I,
      hx.eq, hy.eq, neg_smul, conjTranspose_zero, ← sub_eq_add_neg, sub_eq_zero] at e'
    have hz : (2 : ℂ) • x.1.val = 0 := by
      rw [← e'] at e
      rw [two_smul]
      exact e
    have h1 := (smul_eq_zero.mp hz).resolve_left (by norm_num)
    have h2 : x.2.val = 0 :=
      (smul_eq_zero.mp (e'.symm.trans h1)).resolve_left Complex.I_ne_zero
    exact Prod.ext (Subtype.ext h1) (Subtype.ext h2)
  have dim := LinearMap.finrank_le_finrank_of_injective inj
  have dc : finrank ℝ ℂ = 2 := by rw [finrank_eq_card_basis Complex.basisOneI, Fintype.card_fin]
  have ds : finrank ℝ (Space m) = m^2 * 2 := by
    change finrank ℝ (Matrix (Fin m) (Fin m) ℂ) = _
    rw [finrank_matrix, Fintype.card_fin, dc, ← pow_two]
  rw [finrank_prod, ds, ← Nat.mul_two] at dim
  exact Nat.le_of_mul_le_mul_right dim (by decide)

theorem upper_order {m : ℕ} {D : Space m} (hd : D.IsHermitian)
    {r : ℝ} (hr : ‖D‖ ≤ r) : D ≤ r • (1 : Space m) := by
  let U : Space m := hd.eigenvectorUnitary
  have hu : Uᴴ * U = 1 := hd.eigenvectorUnitary.property.1
  have uh : U * Uᴴ = 1 := hd.eigenvectorUnitary.property.2
  let L : Space m := diagonal (fun i => (hd.eigenvalues i : ℂ))
  have e : D = U * L * Uᴴ := hd.spectral_theorem
  have sqr : ‖D‖^2 = ‖L‖^2 := by
    rw [← frobenius_square, ← frobenius_square, sq, sq, e, conjTranspose_mul,
      conjTranspose_mul, conjTranspose_conjTranspose]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Uᴴ U, hu, Matrix.one_mul, Matrix.trace_mul_comm,
      Matrix.mul_assoc, Matrix.mul_assoc, hu, Matrix.mul_one]
  have cap : ‖L‖ ≤ r := (le_of_sq_le_sq (le_of_eq sqr.symm) (norm_nonneg D)).trans hr
  have each (i : Fin m) : hd.eigenvalues i ≤ r := by
    have h := (Matrix.norm_apply_le_frobenius_norm L i i).trans cap
    rw [show L i i = (hd.eigenvalues i : ℂ) from diagonal_apply_eq _ _,
      Complex.norm_real, Real.norm_eq_abs] at h
    exact (le_abs_self _).trans h
  have pos : (r • (1 : Space m) - L).PosSemidef := by
    have decomp : r • (1 : Space m) - L = diagonal (fun i => ((r - hd.eigenvalues i : ℝ) : ℂ)) := by
      ext i j
      by_cases eq : i = j
      · simp [L, eq, Complex.real_smul]
      · simp [L, eq]
    rw [decomp, posSemidef_diagonal_iff]
    exact fun i => Complex.nonneg_iff.mpr ⟨sub_nonneg.mpr (each i), rfl⟩
  rw [Matrix.le_iff, e]
  have p := pos.mul_mul_conjTranspose_same U
  rwa [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.mul_one,
    Matrix.smul_mul, uh] at p

theorem quant_net {m : ℕ} {K : Type} (A : K → Space m) {δ R t : ℝ}
    (hd : 0 < δ) (hR : 0 < R) (ht : 0 < t) (lt : t < 1)
    (ha : ∀ x, (A x).PosSemidef) (low : ∀ x, δ • (1 : Space m) ≤ A x)
    (upper : ∀ x, ‖A x‖ ≤ R) :
    ∃ s : Finset K, (s.card : ℝ) ≤ (1+2*R*t/((1-t)*δ))^(m^2) ∧
      ∀ y, ∃ x ∈ s, t • A y ≤ A x := by
  let r := (1-t)*δ/t
  have hp := sub_pos.mpr lt
  have hr : 0 < r := div_pos (mul_pos hp hd) ht
  let F (x : K) : herm m := ⟨A x, (ha x).isHermitian⟩
  obtain ⟨s, size, cover⟩ := separated_net F hR hr upper
  refine ⟨s, size.trans ?_, fun y => ?_⟩
  · have e : 2*R/r = 2*R*t/((1-t)*δ) := by unfold r; field_simp
    rw [e]
    exact pow_le_pow_right₀ (le_add_of_nonneg_right (by positivity)) (herm_dim m)
  obtain ⟨x, hx, near⟩ := cover y
  refine ⟨x, hx, ?_⟩
  have close : ‖t • (A y - A x)‖ ≤ (1-t)*δ := by
    rw [norm_smul, Real.norm_of_nonneg ht.le]
    exact (le_div_iff₀' ht).mp near
  have a := upper_order (((ha y).isHermitian.sub (ha x).isHermitian).smul
    (show IsSelfAdjoint t from star_trivial _)) close
  have b : (1-t) • (δ • (1 : Space m)) ≤ (1-t) • A x := by
    rw [Matrix.le_iff, ← smul_sub]
    exact (Matrix.le_iff.mp (low x)).smul hp.le
  rw [smul_smul] at b
  have c := a.trans b
  rwa [smul_sub, sub_smul, one_smul, sub_le_sub_iff_right] at c

end QuantumSpectral
