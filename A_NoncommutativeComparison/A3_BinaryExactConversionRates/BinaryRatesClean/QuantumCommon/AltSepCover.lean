import QuantumCommon.AltSepGram

noncomputable section
namespace QuantumCommon
open Matrix QCert Set Filter
open scoped Topology ComplexOrder

variable {I X J : Type} [Fintype I] [DecidableEq I] [TopologicalSpace X]
  {x : X} {K : Set X}

/-- The scalar test for fixed rational data is open in the matrix. -/
theorem altBox_open (L : I → I → ℚ × ℚ) (r : ℚ) :
    IsOpen {A : Sq I | altBoxCheck A L r} := by
  by_cases hr : 0 < r
  · simp only [altBoxCheck, hr, true_and, Set.ofPred_forall]
    apply isOpen_iInter_of_finite
    intro i
    refine isOpen_lt (continuous_finsetSum _ fun j _ => ?_) continuous_const
    let z (A : Sq I) := A i j -
      ((altRatMatrix L)ᴴ * altRatMatrix L + (r : ℝ) • (1 : Sq I)) i j
    have hz : Continuous z := (continuous_id.matrix_elem i j).sub continuous_const
    exact (Complex.continuous_re.comp hz).abs.add (Complex.continuous_im.comp hz).abs
  · simp [altBoxCheck, hr]

/-- A single rational witness works near the given parameter. -/
theorem altBox_local {A : X → Sq I} (hc : Continuous A) (hp : (A x).PosDef) :
    ∃ (L : I → I → ℚ × ℚ) (r : ℚ), ∀ᶠ y in 𝓝 x, altBoxCheck (A y) L r := by
  obtain ⟨L, r, h⟩ := (altPosDef_iff_rat_box hp.1).mp hp
  exact ⟨L, r, ((altBox_open L r).preimage hc).mem_nhds h⟩

/-- Finitely many choices, including the index of the matrix, suffice for
    the whole compact set. The index type needs no topology. -/
theorem altBox_finite_cover {A : J → X → Sq I} (hk : IsCompact K)
    (hc : ∀ j, Continuous (A j)) (hp : ∀ x ∈ K, ∃ j, (A j x).PosDef) :
    ∃ S : Finset (J × (I → I → ℚ × ℚ) × ℚ), ∀ x ∈ K,
      ∃ t ∈ S, altBoxCheck (A t.1 x) t.2.1 t.2.2 := by
  let U (t : J × (I → I → ℚ × ℚ) × ℚ) :=
    {x | altBoxCheck (A t.1 x) t.2.1 t.2.2}
  have ho (t) : IsOpen (U t) := (altBox_open t.2.1 t.2.2).preimage (hc t.1)
  have hs : K ⊆ ⋃ t, U t := by
    intro x hx
    obtain ⟨j, hj⟩ := hp x hx
    obtain ⟨L, r, h⟩ := (altPosDef_iff_rat_box hj.1).mp hj
    exact mem_iUnion.mpr ⟨(j, L, r), h⟩
  obtain ⟨S, hS⟩ := hk.elim_finite_subcover U ho hs
  refine ⟨S, fun x hx => ?_⟩
  obtain ⟨t, ht, hu⟩ := mem_iUnion₂.mp (hS hx)
  exact ⟨t, ht, hu⟩

end QuantumCommon

