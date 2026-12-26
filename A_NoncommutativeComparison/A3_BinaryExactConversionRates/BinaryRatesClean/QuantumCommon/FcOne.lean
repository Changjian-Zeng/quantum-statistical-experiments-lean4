import QuantumCommon.FcOneJoin

noncomputable section
namespace QuantumCommon
open Matrix QCert BlockDiagMemory
open scoped ComplexOrder Kronecker
set_option maxHeartbeats 1800000

variable {I G U : Type} [Fintype I] [DecidableEq I] [Fintype G] [DecidableEq G]
  [Fintype U] [DecidableEq U] {X : Fin 2 → Sq I} {Y : Fin 2 → Sq G}
  {p r : Fin 2 → ℝ}

/-- The extension preserves the given channel on the full unmarked block.
The same prepared states account for the remaining output slack. -/
theorem fcRows_residual (hx : ∀ i, IsQuantumState (X i))
    (hy : ∀ i, IsQuantumState (Y i)) (hp : ∀ i, 0 ≤ p i) (hu : ∀ i, p i ≤ 1)
    (hr : ∀ i, 0 ≤ r i) (hv : ∀ i, r i ≤ 1) (T : CPTPMap I G)
    (ht : ∀ i, LoewnerLE (((r i * p i : ℝ) : ℂ) • T.apply (X i)) (Y i)) :
    ∃ (L : CPTPMap (I ⊕ Fin 2) G) (R : Fin 2 → Sq G), (∀ i, IsQuantumState (R i)) ∧
      (∀ (Z : Fin 2 → Sq I) (s : Fin 2 → ℝ) (i : Fin 2),
        L.apply (fcRows Z s i) =
          (s i : ℂ) • T.apply (Z i) + ((1-s i : ℝ) : ℂ) • R i) ∧
      ∀ i, Y i - (r i : ℂ) • L.apply (fcRows X p i) = ((1-r i : ℝ) : ℂ) • R i := by
  have hm (i : Fin 2) : r i * p i ∈ Set.Icc (0:ℝ) 1 :=
    ⟨mul_nonneg (hr i) (hp i), (mul_le_of_le_one_left (hp i) (hv i)).trans (hu i)⟩
  have hs (i : Fin 2) : IsQuantumState (T.apply (X i)) :=
    ⟨T.apply_posSemidef (hx i).1, (T.apply_trace _).trans (hx i).2⟩
  choose R hR he using fun i => residual_state (hm i) (hy i) (hs i) (ht i)
  obtain ⟨L,hL⟩ := fcRows_extend_all T R hR
  refine ⟨L,R,hR,hL,fun i => ?_⟩
  rw [hL, ← he i, Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_sub,
    Complex.ofReal_one]
  module

/-- A row-wise scale on the flagged input multiplies its unmarked mass. -/
theorem fcRows_fits_iff (hx : ∀ i, IsQuantumState (X i))
    (hy : ∀ i, IsQuantumState (Y i)) (hp : ∀ i, 0 ≤ p i) (hu : ∀ i, p i ≤ 1)
    (hr : ∀ i, 0 ≤ r i) (hv : ∀ i, r i ≤ 1) :
    FcFits (fcRows X p) Y r ↔ FcFits X Y (fun i => r i * p i) := by
  constructor
  · rintro ⟨L,hL⟩
    obtain ⟨T,R,hR,he⟩ := fcRows_restrict_all L
    refine ⟨T,fun i => ?_⟩
    have h := hL i
    unfold LoewnerLE at h ⊢
    rw [he, smul_add, smul_smul, smul_smul] at h
    have hn : (0:ℂ) ≤ (r i:ℂ) * ((1-p i : ℝ):ℂ) := by
      exact_mod_cast mul_nonneg (hr i) (sub_nonneg.mpr (hu i))
    have hh := h.add ((hR i).1.smul hn)
    rw [← sub_sub, sub_add_cancel] at hh
    simpa only [Complex.ofReal_mul] using hh
  · rintro ⟨T,hT⟩
    obtain ⟨L,R,hR,_,he⟩ := fcRows_residual hx hy hp hu hr hv T hT
    refine ⟨L, fun i => ?_⟩
    unfold LoewnerLE
    rw [he]
    exact (hR i).1.smul (show (0:ℂ) ≤ ((1-r i:ℝ):ℂ) by exact_mod_cast sub_nonneg.mpr (hv i))

/-- Exact conversion with private flags is equivalent to simultaneous domination
by the targets, including absent and certain flags. -/
theorem fcRows_exact_iff (hx : ∀ i, IsQuantumState (X i))
    (hy : ∀ i, IsQuantumState (Y i)) (hp : ∀ i, 0 ≤ p i) (hu : ∀ i, p i ≤ 1) :
    Exact (fcRows X p) Y ↔ FcFits X Y p := by
  have hr (_i : Fin 2) : (0 : ℝ) ≤ 1 := zero_le_one
  have hv (_i : Fin 2) : (1 : ℝ) ≤ 1 := le_rfl
  constructor
  · rintro ⟨L,hL⟩
    have hf : FcFits (fcRows X p) Y (fun _ => 1) := by
      refine ⟨L,fun i => ?_⟩
      simp [LoewnerLE, hL, PosSemidef.zero]
    simpa only [one_mul] using
      (fcRows_fits_iff hx hy hp hu (r := fun _ => 1) hr hv).mp hf
  · rintro ⟨T,hT⟩
    obtain ⟨L,R,_,_,he⟩ := fcRows_residual hx hy hp hu (r := fun _ => 1) hr hv T
      (by simpa only [one_mul] using hT)
    refine ⟨L, fun i => ?_⟩
    symm
    simpa only [Complex.ofReal_one, one_smul, sub_self, Complex.ofReal_zero,
      zero_smul, sub_eq_zero] using he i

end QuantumCommon
