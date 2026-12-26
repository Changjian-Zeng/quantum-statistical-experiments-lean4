import QuantumSpectral.DistanceProfile
/-! Normalize the common component once and read a radial level of the hull. -/
noncomputable section
namespace QuantumSpectral
open Matrix ZeroInterDuality Set
open scoped MatrixOrder ComplexOrder
variable {m : ℕ} {A B : Space m} {S T : Set (Space m)} {r d : ℝ}

variable {X : Space m} {f : ℝ}

def pool (T : Set (Space m)) (r : ℝ) : Set (Space m) :=
  (fun M => Real.exp (-r) • M) '' augmentedTests T r

theorem pool_compact (ht : StateFamily T) (ct : IsCompact T) (r : ℝ) :
    IsCompact (pool T r) :=
  (augmented_compact ht ct r).image (continuous_id.const_smul (Real.exp (-r)))

theorem pool_pos (ht : StateFamily T) (r : ℝ) : ∀ B ∈ pool T r, B.PosSemidef := by
  rintro _ ⟨Z,hz,rfl⟩
  exact (augmented_pos ht r ⟨Z,hz⟩).smul (Real.exp_pos _).le

theorem pool_split (T : Set (Space m)) (r : ℝ) :
    pool T r = (fun M => Real.exp (-r) • M) '' flatStates m ∪ T := by
  ext W
  constructor
  · rintro ⟨Z,hz,rfl⟩
    rcases hz with h|⟨Y,hy,rfl⟩
    · exact Or.inl ⟨_,h,rfl⟩
    · right
      change Real.exp (-r) • (Real.exp r • Y) ∈ T
      rwa [smul_smul,← Real.exp_add,neg_add_cancel,Real.exp_zero,one_smul]
  · rintro (⟨Z,hz,rfl⟩|h)
    · exact ⟨Z,Or.inl hz,rfl⟩
    · exact ⟨_,Or.inr ⟨W,h,rfl⟩,by
        change Real.exp (-r) • (Real.exp r • W) = W
        rw [smul_smul,← Real.exp_add,neg_add_cancel, Real.exp_zero,one_smul]⟩

theorem pool_inclusion (T : Set (Space m)) (r : ℝ) : T ⊆ pool T r := by
  rw [pool_split]
  exact subset_union_right

theorem profile_level (ha : A ∈ flatStates m) (ht : StateFamily T) (ct : IsCompact T)
    (hx : X * Xᴴ = A) (hf : 0 < f) (r : ℝ) :
    f • X ∈ hull (gramSet (pool T r)) ↔ r + Real.log (f^2) ≤ strongRate {A} T r := by
  have ne := ht.1.mono (pool_inclusion T r)
  rw [gram_hull ne (pool_compact ht ct r) (pool_pos ht r),
    (strong_power ha ht ct r _).1]
  have sc : (f • X) * (f • X)ᴴ = f^2 • A := by
    rw [conjTranspose_smul,star_trivial,Matrix.smul_mul,Matrix.mul_smul,
      smul_smul,pow_two,hx]
  rw [sc,Real.exp_add,Real.exp_log (by positivity : 0 < f^2),mul_smul]
  have hfa := ha.1.smul (sq_nonneg f)
  have cancel (n : ℕ) (p : Space m → ℝ) (hp : Trial m n p)
      (Y : ↥(augmentedTests T r)) :
      p (f^2 • A) ≤ p (Real.exp (-r) • Y.val) ↔
      p (Real.exp r • (f^2 • A)) ≤ p Y.val := by
    rw [hp.exp_scale (augmented_pos ht r Y),hp.exp_scale hfa,mul_neg,Real.exp_neg]
    exact le_inv_mul_iff₀ (Real.exp_pos _)
  constructor
  · intro n n' p hp
    obtain ⟨⟨_,Z,hz,rfl⟩,hz'⟩ := n n' p hp
    exact ⟨⟨Z,hz⟩,(cancel _ _ hp ⟨Z,hz⟩).mp hz'⟩
  · intro hh n p hp
    obtain ⟨Y,hy⟩ := hh n p hp
    exact ⟨⟨_,Y.val,Y.property,rfl⟩,(cancel _ _ hp Y).mpr hy⟩

theorem root_cell (ha : A ∈ flatStates m) : CFC.sqrt A * (CFC.sqrt A)ᴴ = A := by
  rw [(CFC.sqrt_nonneg A).posSemidef.isHermitian.eq,CFC.sqrt_mul_sqrt_self _ ha.1.nonneg]

theorem profile_exact (ha : A ∈ flatStates m) (ht : StateFamily T) (ct : IsCompact T)
    (hf : f = topOverlap A T) (hr : Real.exp (-r) < f^2) :
    r - strongRate {A} T r = cappedLog r (f^2) ↔
      f • CFC.sqrt A ∈ hull (gramSet (pool T r)) := by
  have h : 0 < f := by
    have nn : 0 ≤ f := hf.symm ▸ (profile_bound ha ht ct).1
    apply lt_of_le_of_ne nn
    intro e
    rw [← e,zero_pow (by decide : 2 ≠ 0)] at hr
    exact (Real.exp_pos _).asymm hr
  rw [profile_level ha ht ct (root_cell ha) h r]
  have upper := cappedLog_fidelity ha ht ct r
  rw [← hf] at upper
  rw [cappedLog,max_eq_right hr.le] at upper ⊢
  constructor <;> intro u <;> linarith

end QuantumSpectral
