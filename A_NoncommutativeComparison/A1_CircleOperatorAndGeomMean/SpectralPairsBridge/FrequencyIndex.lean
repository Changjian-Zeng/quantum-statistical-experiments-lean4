import Mathlib
noncomputable section
namespace SpectralPairs
open Filter Topology

def SparseAbove (S : Set ℝ) := ∀ a : ℝ, 0 < a → {x | x ∈ S ∧ a ≤ x}.Finite

def clustered {L : Type} (a : L → ℝ) (label : L → ℝ × ℕ) (x : ℝ × ℕ) :=
  ∑' i : {i // label i = x}, a i.val

theorem clustered_sum {L : Type} {a : L → ℝ} (ha : Summable a)
    (label : L → ℝ × ℕ) : Summable (clustered a label) :=
  ((Equiv.sigmaFiberEquiv label).summable_iff.mpr ha).sigma

theorem clustered_support {L : Type} (a : L → ℝ) (label : L → ℝ × ℕ) {x : ℝ × ℕ}
    (h : clustered a label x ≠ 0) : ∃ i, label i = x := by
  by_contra! n
  have : IsEmpty {i // label i = x} := ⟨fun i => n i.val i.property⟩
  simp [clustered] at h

theorem clustered_eval {L : Type} {a : L → ℝ} (label : L → ℝ × ℕ)
    (f : ℝ × ℕ → ℝ) (hs : Summable fun i => a i * f (label i)) :
    ∑' i, a i * f (label i) = ∑' x, clustered a label x * f x := by
  let e := Equiv.sigmaFiberEquiv label
  have split := (e.summable_iff.mpr hs).tsum_sigma
  simp only [Function.comp_apply] at split
  rw [← e.tsum_eq (fun i => a i * f (label i)),split]
  refine tsum_congr fun x => ?_
  unfold clustered
  rw [← tsum_mul_right]
  refine tsum_congr fun i => ?_
  change a i.val * f (label i.val) = _
  rw [i.property]

theorem greatest_base {S : Set ℝ} (s : SparseAbove S)
    (p : ∀ x ∈ S, 0 < x) {a : ℝ × ℕ → ℝ}
    (inc : ∀ i, a i ≠ 0 → i.1 ∈ S) (h : ∃ i, a i ≠ 0) :
    ∃ x k, a (x,k) ≠ 0 ∧ 0 < x ∧ ∃ r, 0 < r ∧ r < x ∧
      ∀ y l, a (y,l) ≠ 0 → (y ≤ r ∨ (y = x ∧ k ≤ l)) := by
  classical
  obtain ⟨⟨b,n⟩,hb⟩ := h
  let T := {y : ℝ | b ≤ y ∧ ∃ j, a (y,j) ≠ 0}
  have ft : T.Finite := (s b (p b (inc _ hb))).subset (by
    rintro y ⟨le,j,nz⟩; exact ⟨inc _ nz,le⟩)
  obtain ⟨x,⟨bx,hx⟩,mx⟩ := Set.exists_max_image T id ft ⟨b,le_rfl,n,hb⟩
  have px : 0 < x := (p b (inc _ hb)).trans_le bx
  let U := {y | (y ∈ S ∧ x/2 ≤ y) ∧ y < x}
  have fu : U.Finite := (s (x/2) (by positivity)).subset fun _ h => h.1
  obtain ⟨r,hr,br⟩ := Set.exists_max_image (insert (x/2) U) id (fu.insert _) ⟨_,Set.mem_insert ..⟩
  have l : x/2 ≤ r := br _ (Set.mem_insert ..)
  have u : r < x := by rcases hr with e|z; · rw [e]; linarith
                       exact z.2
  refine ⟨x, Nat.find hx, Nat.find_spec hx, px,r,by linarith,u,?_⟩
  intro y j nz
  rcases lt_or_ge y x with small|large
  · left
    by_cases low : x/2 ≤ y
    · exact br y (Or.inr ⟨⟨inc _ nz,low⟩,small⟩)
    linarith
  have eq : y = x := (show y ≤ x from mx y ⟨bx.trans large,j,nz⟩).antisymm large
  subst y
  exact Or.inr ⟨rfl,Nat.find_min' hx nz⟩

end SpectralPairs

