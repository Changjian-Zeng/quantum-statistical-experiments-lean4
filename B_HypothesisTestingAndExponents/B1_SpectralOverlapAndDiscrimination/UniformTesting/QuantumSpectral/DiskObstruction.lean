import QuantumSpectral.DiskSlice

/-! A disk separator obstructs all paths at the same or greater positive trace. -/
namespace QuantumSpectral
open Matrix Set

variable {m : ℕ}

theorem disk_no_path {A B : Set (Space m)} {t : ℝ} (h : DiskCut A B t) :
    ¬ SlicePath A B t := by
  obtain ⟨U, ⟨p, hp, small, large⟩, l, r⟩ := h
  rintro ⟨x, hx, y, hy, γ, hγ⟩
  let z (s : unitInterval) : TraceSlice (hull (A ∪ B)) t := ⟨γ s, hγ s⟩
  let g (s : unitInterval) := ‖p (γ s)‖
  have cg : Continuous g := (hp.cont.comp γ.continuous).norm
  have gl : g 0 < 1 := small (z 0) (l _ (by simpa [z] using hx))
  have gr : 1 < g 1 := large (z 1) (r _ (by simpa [z] using hy))
  obtain ⟨s, _, hs⟩ := intermediate_value_Icc
    (show (0 : unitInterval) ≤ 1 from bot_le) cg.continuousOn
    (show (1 : ℝ) ∈ Set.Icc (g 0) (g 1) from ⟨gl.le, gr.le⟩)
  by_cases mem : z s ∈ U
  · exact (small _ mem).ne hs
  · exact (large _ mem).ne hs.symm

theorem shrink_path {S R : Set (Space m)} {t a : ℝ}
    (p : SlicePath (leftDomain S) (rightDomain R) t) (ha : 0 ≤ a) (hb : a ≤ 1) :
    SlicePath (leftDomain S) (rightDomain R) (a*t) := by
  obtain ⟨x, hx, y, hy, γ, hγ⟩ := p
  have b : ‖(a:ℂ)‖ ≤ 1 := by rwa [Complex.norm_real, Real.norm_of_nonneg ha]
  have stable (Z : Space m) (hZ : Z ∈ leftDomain S ∪ rightDomain R) :
      (a:ℂ) • Z + 0 ∈ leftDomain S ∪ rightDomain R := by
    rw [add_zero]
    exact hZ.imp (left_smul b) (right_smul b)
  have c : Continuous (fun Z : Space m => (a:ℂ) • Z) := by fun_prop
  refine ⟨_, left_smul b hx, _, right_smul b hy, γ.map c, fun s => ?_⟩
  change (a:ℂ) • γ s ∈ hull (leftDomain S ∪ rightDomain R) ∧
    ((a:ℂ) • γ s).trace = ((a*t:ℝ):ℂ)
  constructor
  · simpa only [add_zero] using hull_affine stable (hγ s).1
  · rw [trace_smul, (hγ s).2, smul_eq_mul, Complex.ofReal_mul]

theorem disk_radius {S R : Set (Space m)} {d r t : ℝ} (ht : 0 < t)
    (h : DiskCut (leftDomain (rootAt d '' S)) (rightDomain (rootAt r '' R)) t) :
    pathRadius S R d r ≤ t := by
  apply csSup_le (Set.insert_nonempty _ _)
  intro u hu
  rcases hu with e | ⟨hu, p⟩
  · exact e.trans_le ht.le
  · by_contra! lt
    have bad := shrink_path p (div_nonneg ht.le hu.le) ((div_le_one hu).mpr lt.le)
    rw [div_mul_cancel₀ _ hu.ne'] at bad
    exact disk_no_path h bad

end QuantumSpectral
