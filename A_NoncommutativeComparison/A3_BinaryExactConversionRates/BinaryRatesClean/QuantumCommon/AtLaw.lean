import QuantumCommon.AtFrame
noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory QCert Real
open scoped ComplexOrder MatrixOrder Kronecker
set_option maxHeartbeats 2000000
variable {D : Type} [Fintype D] [DecidableEq D]

omit [Fintype D] [DecidableEq D] in
def atOverlap (c : D → ℝ) (x : Option D) : ℝ := x.elim 0 c

def atLaw (p : D → ℝ) (x : Option D) : ℝ :=
  x.elim (1-∑ g, p g) p

omit [DecidableEq D] in
theorem atLaw_sum (p : D → ℝ) : ∑ g, atLaw p g = 1 := by
  rw [Fintype.sum_option]
  simp [atLaw]

omit [DecidableEq D] in
theorem atLaw_nonneg {p : D → ℝ} (hp : ∀ g, 0 ≤ p g) (h : ∑ g, p g ≤ 1)
    (x : Option D) : 0 ≤ atLaw p x := by
  cases x
  · exact sub_nonneg.mpr h
  · exact hp _

omit [Fintype D] [DecidableEq D] in
theorem atOverlap_bounds {c : D → ℝ} (h : ∀ g, c g ∈ Set.Icc (0:ℝ) 1)
    (x : Option D) : atOverlap c x ∈ Set.Icc (0:ℝ) 1 := by
  cases x
  · exact ⟨le_rfl,zero_le_one⟩
  · exact h _

def atTagged (s : D → ℝ) (p : Fin 2 → D → ℝ) (i : Fin 2) : Sq (Option D × Fin 2) :=
  atMix (atOverlap s) (atLaw (p i)) i

theorem atTagged_state {s : D → ℝ} {p : Fin 2 → D → ℝ}
    (hs : ∀ x, s x ∈ Set.Icc (0:ℝ) 1)
    (hp : ∀ i x, 0 ≤ p i x) (hm : ∀ i, ∑ x, p i x ≤ 1) (i : Fin 2) :
    IsQuantumState (atTagged s p i) :=
  atMix_state _ _ (fun g => (atOverlap_bounds hs g).1) (fun g => (atOverlap_bounds hs g).2)
    (atLaw_nonneg (hp i) (hm i)) (atLaw_sum _) i

theorem atTagged_weak (s : D → ℝ) (p : Fin 2 → D → ℝ)
    (hm : ∀ i, ∑ x, p i x ≤ 1) (i : Fin 2) :
    (∑ g, (p i g:ℂ) • vecProj (atVec (atOverlap s) i (some g))) ≤ atTagged s p i := by
  rw [atTagged,atMix_sum,Fintype.sum_option]
  apply le_add_of_nonneg_left
  exact ((vecProj_posSemidef _).smul (show (0:ℂ) ≤ (atLaw (p i) none:ℂ) by
    exact_mod_cast (sub_nonneg.mpr (hm i)))).nonneg

omit [DecidableEq D] in
theorem atMass [Nonempty D] {p : D → ℝ} (hb : ∀ i, p i ≤ 1) :
    ∑ g, p g / Fintype.card D ≤ 1 := by
  rw [← Finset.sum_div,div_le_iff₀ (by positivity : (0:ℝ) < Fintype.card D)]
  simpa using Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => hb i)

end QuantumCommon
