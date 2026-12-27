import Mathlib

namespace ArithmeticCriticalObstruction
open Finset

def cutLen (a b c d : ℝ) := max 0 (min b d - max a c)

theorem cut_swap (a b c d : ℝ) : cutLen a b c d = cutLen c d a b := by
  rw [cutLen,cutLen,min_comm,max_comm a]

theorem cut_diff {a b c d : ℝ} (_h : a ≤ b) (k : c ≤ d) :
    cutLen a b c d = min b (max a d) - min b (max a c) := by
  unfold cutLen
  rcases le_total d a with e|e
  · rw [max_eq_left e,max_eq_left (k.trans e),sub_self]
    exact max_eq_left (sub_nonpos.mpr ((min_le_right _ _).trans e))
  rw [max_eq_right e]
  rcases le_total b (max a c) with f|f
  · rw [min_eq_left f, min_eq_left (f.trans (max_le e k)), sub_self]
    exact max_eq_left (sub_nonpos.mpr f)
  rw [min_eq_right f, max_eq_right (sub_nonneg.mpr (le_min f (max_le e k)))]

variable {A B : Type} {K : Type} [LinearOrder K]

def prior (s : Finset A) (r : A → K) (p : A → ℝ) (i : A) :=
  ∑ j ∈ s with r j < r i, p j

theorem telescopes (r : A → K) (hr : Function.Injective r) (p : A → ℝ)
    (F : ℝ → ℝ) (s : Finset A) :
    ∑ i ∈ s, (F (prior s r p i + p i) - F (prior s r p i)) =
      F (∑ i ∈ s, p i) - F 0 := by
  classical
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with e|e
    · simp [e]
    obtain ⟨i, hi, hm⟩ := exists_max_image s r e
    have h := ih (s.erase i) (erase_ssubset hi)
    have ai : prior s r p i = ∑ j ∈ s.erase i, p j := by
      unfold prior
      congr 1
      ext j
      simp only [mem_filter,mem_erase]
      exact ⟨fun ⟨a,b⟩ => ⟨fun e => b.ne (congrArg r e),a⟩,
        fun ⟨a,b⟩ => ⟨b, lt_of_le_of_ne (hm j b) (fun e => a (hr e))⟩⟩
    have aj (j) (hj : j ∈ s.erase i) : prior s r p j = prior (s.erase i) r p j := by
      unfold prior
      congr 1
      ext k
      simp only [mem_filter,mem_erase]
      exact ⟨fun ⟨a,b⟩ => ⟨⟨fun e => (b.trans_le (hm j (mem_of_mem_erase hj))).ne
        (congrArg r e),a⟩,b⟩, fun ⟨a,b⟩ => ⟨a.2,b⟩⟩
    rw [← sum_erase_add _ _ hi, ai, ← sum_erase_add _ p hi]
    have g : ∀ j ∈ s.erase i, F (prior s r p j + p j) - F (prior s r p j) =
        F (prior (s.erase i) r p j + p j) - F (prior (s.erase i) r p j) :=
      fun j hj => by rw [aj j hj]
    rw [sum_congr rfl g, h]
    ring

theorem cut_sum (r : A → K) (hr : Function.Injective r) (p : A → ℝ)
    (s : Finset A) (hp : ∀ i, 0 ≤ p i) {a b : ℝ} (ha : 0 ≤ a)
    (hab : a ≤ b) (hb : b ≤ ∑ i ∈ s, p i) :
    ∑ i ∈ s, cutLen a b (prior s r p i) (prior s r p i + p i) = b - a := by
  simp_rw [fun i => cut_diff hab (le_add_of_nonneg_right (hp i) :
    prior s r p i ≤ prior s r p i + p i)]
  have t := telescopes r hr p (fun x => min b (max a x)) s
  rw [max_eq_right (hab.trans hb), min_eq_left hb, max_eq_left ha, min_eq_right hab] at t
  exact t

theorem prior_le {s : Finset A} {r : A → K} {p : A → ℝ} (hr : Function.Injective r)
    {i : A} (hi : i ∈ s) :
    prior s r p i + p i = ∑ j ∈ s with r j ≤ r i, p j := by
  classical
  rw [← sum_erase_add _ _ (mem_filter.mpr ⟨hi,(le_rfl : r i ≤ r i)⟩)]
  apply congrArg (· + p i)
  unfold prior
  apply sum_congr _ (fun _ _ => rfl)
  ext j
  simp only [mem_filter,mem_erase]
  exact ⟨fun ⟨a,b⟩ => ⟨fun e => b.ne (congrArg r e),a,b.le⟩,
    fun ⟨a,c,b⟩ => ⟨c,lt_of_le_of_ne b (fun e => a (hr e))⟩⟩

def key [Fintype A] (f : A → ℕ) (i : A) (e : A ≃ Fin (Fintype.card A) := Fintype.equivFin A) : ℕ ×ₗ Fin (Fintype.card A) :=
  toLex (f i, e i)

theorem key_inj [Fintype A] (f : A → ℕ) : Function.Injective (key f) := by
  intro i j e
  exact (Fintype.equivFin A).injective (congrArg (fun x => (ofLex x).2) e)

theorem key_lt [Fintype A] {f : A → ℕ} {i j : A} (h : f i < f j) :
    key f i < key f j := Prod.Lex.left _ _ h

end ArithmeticCriticalObstruction

