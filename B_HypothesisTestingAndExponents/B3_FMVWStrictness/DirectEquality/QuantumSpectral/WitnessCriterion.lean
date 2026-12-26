import QuantumSpectral.LinearPeakUnion

/-! Single positive witnesses. The quantifier over the witness precedes
every block length. All rates below use the actual success functional. -/
noncomputable section
namespace QuantumSpectral
open Matrix ZeroInterDuality Set
open scoped MatrixOrder ComplexOrder
variable {m : ℕ} {A B : Space m} {S T : Set (Space m)} {r d : ℝ}

variable {G X : Space m} {a : ℝ}

def oneWitness (S T : Set (Space m)) (r : ℝ) : Prop :=
  ∃ G ∈ bareRegion T, strongRate S {G} r = strongRate S T r

theorem pos_of_bare (hg : G ∈ bareRegion T) : Positive.PositiveFamily {G} :=
  ⟨by rintro _ rfl; exact hg.1,isCompact_singleton⟩

theorem positive_family_of_states (ht : StateFamily T) (ct : IsCompact T) :
    Positive.PositiveFamily T := ⟨fun Y hy => (ht.2 Y hy).1,ct⟩

theorem one_label_le (ha : A ∈ flatStates m) (ht : StateFamily T) (ct : IsCompact T)
    (hg : G ∈ bareRegion T) (r : ℝ) :
    strongRate {A} {G} r ≤ strongRate {A} T r := by
  let a := strongRate {A} {G} r
  obtain ⟨Y,hy⟩ := gram_root (ha.1.smul (Real.exp_pos a).le)
  apply (Positive.gram_rate ha (positive_family_of_states ht ct) r a hy).mp
  exact singleUnion_subset_commonHull ht ct r
    ⟨G,hg,(Positive.gram_rate ha (pos_of_bare hg) r a hy).mpr le_rfl⟩

theorem one_level (ha : A ∈ flatStates m) (hx : X * Xᴴ = Real.exp a • A) :
    X ∈ singleUnion T r ↔ ∃ G ∈ bareRegion T, a ≤ strongRate {A} {G} r := by
  exact ⟨fun ⟨G,hg,h⟩ => ⟨G,hg,(Positive.gram_rate ha (pos_of_bare hg) r a hx).mp h⟩,
    fun ⟨G,hg,h⟩ => ⟨G,hg,(Positive.gram_rate ha (pos_of_bare hg) r a hx).mpr h⟩⟩

theorem boundary_witness (ha : A ∈ flatStates m) (ht : StateFamily T) (ct : IsCompact T)
    (r : ℝ) :
    oneWitness {A} T r ↔
    Real.exp (strongRate {A} T r / 2) • CFC.sqrt A ∈ singleUnion T r := by
  let e := strongRate {A} T r
  have hx : (Real.exp (e/2) • CFC.sqrt A) * (Real.exp (e/2) • CFC.sqrt A)ᴴ =
      Real.exp e • A := by
    rw [conjTranspose_smul,star_trivial,Matrix.smul_mul,Matrix.mul_smul,
      smul_smul,← Real.exp_add,add_halves,root_cell ha]
  rw [one_level ha hx]
  exact ⟨fun ⟨G,hg,g⟩ => ⟨G,hg,g.ge⟩,
    fun ⟨G,hg,g⟩ => ⟨G,hg,le_antisymm (one_label_le ha ht ct hg r) g⟩⟩

theorem ray_decompose (hx : X ≠ 0) :
    ∃ A ∈ flatStates m, ∃ a : ℝ, X * Xᴴ = Real.exp a • A := by
  have n : 0 < sq X := by
    have h : 0 ≤ sq X := (Complex.nonneg_iff.mp (posSemidef_conjTranspose_mul_self X).trace_nonneg).1
    exact lt_of_le_of_ne h (fun e => hx (eq_zero_of_sq X e.symm))
  have e : (X*Xᴴ).trace = (sq X : ℂ) := by
    rw [trace_mul_comm]
    exact Complex.ext rfl (Complex.nonneg_iff.mp
      (posSemidef_conjTranspose_mul_self X).trace_nonneg).2.symm
  refine ⟨(sq X)⁻¹ • (X*Xᴴ),⟨(posSemidef_self_mul_conjTranspose X).smul
    (inv_pos.mpr n).le,?_⟩,Real.log (sq X),?_⟩
  · rw [trace_smul,e,Complex.real_smul,Complex.ofReal_inv,
      inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr n.ne')]
  · rw [Real.exp_log n, smul_smul,mul_inv_cancel₀ n.ne',one_smul]

theorem all_witness_iff (ht : StateFamily T) (ct : IsCompact T) (r : ℝ) :
    (∀ A ∈ flatStates m, oneWitness {A} T r) ↔ hull (singleUnion T r) = singleUnion T r := by
  rw [hull_singleUnion ht ct r]
  constructor
  · intro h
    apply Subset.antisymm _ (singleUnion_subset_commonHull ht ct r)
    intro Y hy
    by_cases z : Y = 0
    · exact z.symm ▸ zero_mem_singleUnion ht r
    obtain ⟨D,hd,u,e⟩ := ray_decompose z
    obtain ⟨Z,hz,g⟩ := h D hd
    refine (one_level hd e).mpr ⟨Z,hz,?_⟩
    rw [g]
    exact (Positive.gram_rate hd (positive_family_of_states ht ct) r u e).mp hy
  · intro h A hA
    obtain ⟨Y,hy⟩ := gram_root (hA.1.smul (Real.exp_pos (strongRate {A} T r)).le)
    have j : Y ∈ commonHull T r :=
      (Positive.gram_rate hA (positive_family_of_states ht ct) r _ hy).mpr le_rfl
    obtain ⟨Z,hz,le⟩ := (one_level hA hy).mp (h ▸ j)
    exact ⟨Z,hz,le_antisymm (one_label_le hA ht ct hz r) le⟩

end QuantumSpectral
