import QuantumSpectral.PathCut
noncomputable section
namespace QuantumSpectral
open Matrix
open scoped MatrixOrder ComplexOrder
variable {m : ℕ}
open Filter Set ZeroInterDuality
variable {I J : Type} [Nonempty I] [Nonempty J]

theorem worst_level {K : Type} [Nonempty K] (o : Bool) (d : ℝ) (f : ℕ → K → ℝ)
    (bd : ∀ n, BddAbove (range (f n))) :
    (d : EReal) < level o (fun n => expo n (⨆ i, f n i)) ↔
      ∃ u > d, Occ o (fun n => ∀ i, scale u n * f n i ≤ 1) := by
  have step (u : ℝ) {n : ℕ} (hn : 0 < n) :
      (u:EReal) ≤ expo n (⨆ i, f n i) ↔ ∀ i, scale u n * f n i ≤ 1 := by
    rw [expo_iff hn, ← le_div_iff₀' (scale_pos u n),ciSup_le_iff (bd n)]
    simp only [le_div_iff₀' (scale_pos u n)]
  have pos : ∀ᶠ n : ℕ in atTop, 0 < n := eventually_gt_atTop 0
  rw [level_iff]
  constructor
  · rintro ⟨u,hu,h⟩
    exact ⟨u,hu,(h.and_eventually pos).mono fun n hn => (step u hn.2).mp hn.1⟩
  · rintro ⟨u,hu,h⟩
    exact ⟨u,hu,(h.and_eventually pos).mono fun n hn => (step u hn.2).mpr hn.1⟩

def compactRate (X : I → Space m) (Y : J → Space m) (o : Bool) (r : ℝ) : EReal :=
  ⨆ T : (n : ℕ) → Space (m^n), ⨆ (_ : ∀ n, Eff (T n)),
    ⨆ (_ : (r : EReal) < level false
      (fun n => expo n (⨆ j, (repeated Y n j * T n).trace.re))),
      level o (fun n => expo n (⨆ i, (repeated X n i * (1-T n)).trace.re))

omit [Nonempty I] in
theorem error_bounded {X : I → Space m} (kx : IsCompact (range X)) (n : ℕ) (T : Space (m^n)) :
    BddAbove (range fun i => (repeated X n i * T).trace.re) := by
  have tr : Poly (fun Z : Space (m^n) => Z.trace) :=
    poly_sum Finset.univ (fun Z i => Z i i) (fun i => Poly.entry i i)
  have h : Continuous (fun Z : Space m => (matTensorPow Z n * T).trace.re) :=
    Complex.continuous_re.comp (tr.cont.comp ((word_continuous n).mul continuous_const))
  refine (kx.image h).bddAbove.mono ?_
  rintro _ ⟨i,rfl⟩
  exact ⟨X i,⟨i,rfl⟩,rfl⟩

theorem compact_lt {X : I → Space m} {Y : J → Space m}
    (kx : IsCompact (range X)) (ky : IsCompact (range Y)) (o : Bool) (d r : ℝ) :
    (d:EReal) < compactRate X Y o r ↔ possible (repeated X) (repeated Y) o d r := by
  simp only [compactRate,lt_iSup_iff,possible,exists_prop]
  apply exists_congr
  intro T
  apply and_congr_right
  intro _
  rw [worst_level false r (fun n j => (repeated Y n j * T n).trace.re)
      (fun n => error_bounded ky n (T n)),
    worst_level o d (fun n i => (repeated X n i * (1-T n)).trace.re)
      (fun n => error_bounded kx n (1-T n))]
  constructor
  · rintro ⟨⟨v,hv,b⟩,u,hu,a⟩
    exact ⟨u,hu,v,hv,a,b⟩
  · rintro ⟨u,hu,v,hv,a,b⟩
    exact ⟨⟨v,hv,b⟩,u,hu,a⟩

theorem compact_finite [Fintype I] [Fintype J] (X : I → Space m) (Y : J → Space m)
    (o : Bool) (r : ℝ) : compactRate X Y o r = direct (repeated X) (repeated Y) o r :=
  cuts_equal fun d => (compact_lt (finite_range X).isCompact (finite_range Y).isCompact o d r).trans
    (direct_lt _ _ o d r).symm

end QuantumSpectral
