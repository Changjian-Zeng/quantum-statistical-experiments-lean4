import DiagonalDecision
noncomputable section
namespace MultipleDecisions
open Matrix BlockDiagMemory
open scoped MatrixOrder ComplexOrder
variable {I H : Type} [Fintype I] [Fintype H] [DecidableEq H]

variable [LinearOrder I]

def active (v : I → ℝ) (g : I) (a : I × I) :=
  (if a.1 = g then v a.2 else 0) + (if a.2 = g then v a.1 else 0)

theorem active_sum (v : I → ℝ) (g : I) :
    ∑ e : Edge I, active v g e.val = ∑ i, v i - v g := by
  rw [← Finset.sum_subtype (Finset.univ.filter (fun a : I × I => a.1 < a.2))
    (by simp) (active v g), Finset.sum_filter, Fintype.sum_prod_type]
  have t (i j : I) : (if i < j then active v g (i,j) else 0) =
      (if i = g then (if g < j then v j else 0) else 0) +
      (if j = g then (if i < g then v i else 0) else 0) := by
    by_cases a : i = g <;> by_cases b : j = g <;> simp [active,a,b]
  simp only [t, Finset.sum_add_distrib,Finset.sum_ite_irrel,Finset.sum_ite_eq',
    Finset.mem_univ,ite_true]
  simp only [Finset.sum_const_zero,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  rw [← Finset.sum_add_distrib,eq_sub_iff_add_eq,
    ← show ∑ i : I, (if i = g then v i else 0) = v g by simp, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rcases lt_trichotomy i g with h|h|h
  · simp [h,h.ne,h.not_gt]
  · simp [h]
  · simp [h,h.ne',h.not_gt]

def commonPart (v : I → ℝ) (e : Edge I) (k : I) :=
  if k = e.val.1 ∨ k = e.val.2 then 0 else min (min (v e.val.1) (v e.val.2)) (v k)

def triple (v : I → ℝ) := ∑ e : Edge I, ∑ k, commonPart v e k

theorem triple_bound (v : I → ℝ) (hv : ∀ i, 0 ≤ v i) (g : I) (hg : ∀ i, v i ≤ v g) :
    let d := (∑ e : Edge I, min (v e.val.1) (v e.val.2)) - (∑ i, v i - v g)
    0 ≤ d ∧ d ≤ triple v := by
  dsimp
  rw [← active_sum,← Finset.sum_sub_distrib]
  have h (e : Edge I) : min (v e.val.1) (v e.val.2) - active v g e.val = commonPart v e g := by
    rcases e with ⟨⟨i,j⟩,h⟩
    change i < j at h
    by_cases a : i = g
    · subst g
      simp [active,commonPart,h.ne,h.ne',min_eq_right (hg j)]
    by_cases b : j = g
    · subst g
      simp [active,commonPart,h.ne,h.ne',min_eq_left (hg i)]
    simp [active,commonPart,a,b,Ne.symm a,Ne.symm b,
      min_eq_left ((min_le_left (v i) (v j)).trans (hg i))]
  simp_rw [h]
  have p (e : Edge I) (k) : 0 ≤ commonPart v e k := by
    unfold commonPart
    split
    · exact le_rfl
    exact le_min (le_min (hv _) (hv _)) (hv _)
  exact ⟨Finset.sum_nonneg fun e _ => p e g, Finset.sum_le_sum fun e _ =>
    Finset.single_le_sum (fun k _ => p e k) (Finset.mem_univ _)⟩

omit [Fintype I] in
theorem common_mono {v u : I → ℝ} (h : v ≤ u) (e : Edge I) (k : I) :
    commonPart v e k ≤ commonPart u e k := by
  unfold commonPart
  split
  · exact le_rfl
  exact min_le_min (min_le_min (h _) (h _)) (h _)

theorem diagonal_additivity [Nonempty I] {p : I → H → ℝ} (hp : table p)
    {w : I → ℝ} (hw : ∀ i, 0 ≤ w i) :
    let d := pairSum (states p) w - optimum (weighted w) (error (states p))
    0 ≤ d ∧ d ≤ ∑ x, triple (fun i => w i * p i x) := by
  dsimp
  have a (x : H) : ∃ g, ∀ i, w i * p i x ≤ w g * p g x := by
    obtain ⟨g,_,hg⟩ := Finset.exists_max_image Finset.univ (fun i => w i * p i x)
      Finset.univ_nonempty
    exact ⟨g,fun i => hg i (Finset.mem_univ _)⟩
  choose g hg using a
  rw [diagonal_opt hp hw g hg,pairSum]
  simp_rw [diagonal_edge hp hw]
  rw [Finset.sum_comm,← Finset.sum_sub_distrib]
  have t (x) := triple_bound (fun i => w i * p i x)
    (fun i => mul_nonneg (hw i) (hp.1 i x)) (g x) (hg x)
  exact ⟨Finset.sum_nonneg (fun x _ => (t x).1),Finset.sum_le_sum (fun x _ => (t x).2)⟩

theorem diagonal_uniform [Nonempty I] {p : I → H → ℝ} (hp : table p) :
    additive (states p) (∑ x, triple (fun i => p i x)) := by
  intro w hw
  obtain ⟨a,b⟩ := diagonal_additivity hp hw.1
  rw [abs_sub_comm, abs_of_nonneg a]
  refine b.trans (Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun e _ =>
    Finset.sum_le_sum fun k _ => common_mono ?_ e k)
  intro i
  have h : w i ≤ 1 := (Finset.single_le_sum (fun j _ => hw.1 j) (Finset.mem_univ i)).trans_eq hw.2
  exact mul_le_of_le_one_left (hp.1 i x) h

end MultipleDecisions
