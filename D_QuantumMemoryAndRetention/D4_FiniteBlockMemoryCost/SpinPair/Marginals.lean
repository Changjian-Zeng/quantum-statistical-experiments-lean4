import Mathlib
noncomputable section
namespace GroupSampling
open Finset
variable {I : Type} [Fintype I] [DecidableEq I] {k : ℕ} {p q : I → ℝ}

abbrev Sample (I : Type) (k : ℕ) := {s : Finset I // s.card ≤ k}

def bit (s : Sample I k) (i : I) : ℝ := if i ∈ s.val then 1 else 0

structure Law (p : I → ℝ) (k : ℕ) where
  mass : Sample I k → ℝ
  positive : ∀ s, 0 ≤ mass s
  total : ∑ s, mass s = 1
  exact_mass : ∀ i, ∑ s, mass s * bit s i = p i

def Fraction (p : I → ℝ) (i : I) := 0 < p i ∧ p i < 1

def interior (p : I → ℝ) : Finset I :=
  univ.filter (fun i => 0 < p i ∧ p i < 1)

def shift (p : I → ℝ) (i j : I) (r : ℝ) (l : I) :=
  p l + (if l = i then r else 0) - (if l = j then r else 0)

omit [Fintype I] in
theorem bit_nonneg (s : Sample I k) (i : I) : 0 ≤ bit s i := by
  unfold bit
  split <;> norm_num

theorem point_mass (s : Sample I k) : Nonempty (Law (bit s) k) := by
  refine ⟨⟨fun t => if t = s then 1 else 0, ?_,by simp,?_⟩⟩
  · intro t
    split <;> norm_num
  intro i
  simp

theorem blend {r : I → ℝ} {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (tot : a+b=1)
    (P : Nonempty (Law p k)) (Q : Nonempty (Law q k))
    (mix : ∀ i, r i = a * p i + b * q i) : Nonempty (Law r k) := by
  obtain ⟨P⟩ := P
  obtain ⟨Q⟩ := Q
  refine ⟨⟨fun s => a * P.mass s + b * Q.mass s,
    fun s => add_nonneg (mul_nonneg ha (P.positive s)) (mul_nonneg hb (Q.positive s)),?_,?_⟩⟩
  · rw [sum_add_distrib,← mul_sum,← mul_sum,P.total,Q.total,mul_one,mul_one,tot]
  intro i
  simp only [add_mul,mul_assoc,sum_add_distrib,← mul_sum,P.exact_mass,Q.exact_mass,mix i]

omit [DecidableEq I] in
theorem ones_bound {p : I → ℝ} (lo : ∀ i, 0 ≤ p i) :
    (((univ.filter fun i => p i = 1).card : ℕ) : ℝ) ≤ ∑ i, p i := by
  have h := sum_le_sum_of_subset_of_nonneg
    (s := univ.filter fun i => p i = 1) (t := univ) (f := p)
    (subset_univ _) (fun i _ _ => lo i)
  refine le_trans ?_ h
  rw [sum_congr rfl (g := fun _ => (1:ℝ)) (fun i hi => (mem_filter.mp hi).2)]
  simp

theorem almost_integral (lo : ∀ i, 0 ≤ p i) (hi : ∀ i, p i ≤ 1)
    (tot : ∑ i, p i ≤ k) (small : ∀ i j, Fraction p i → Fraction p j → i = j) :
    Nonempty (Law p k) := by
  let S := univ.filter fun i => p i = 1
  have lower : S.card ≤ k := by exact_mod_cast (ones_bound lo).trans tot
  let s : Sample I k := ⟨S,lower⟩
  have e (l) (h : ¬ Fraction p l) : p l = bit s l := by
    by_cases h1 : p l = 1
    · simp [bit,s,S,h1]
    have z : p l = 0 := (lo l).eq_or_lt.elim Eq.symm
      (fun g => (h ⟨g,lt_of_le_of_ne (hi l) h1⟩).elim)
    simp [bit,s,S,z]
  by_cases h : ∃ i, Fraction p i
  · obtain ⟨i,f⟩ := h
    have ne : i ∉ S := fun h => f.2.ne (mem_filter.mp h).2
    have t : (S.card : ℝ) + p i ≤ k := by
      have g := sum_le_sum_of_subset_of_nonneg (f := p)
        (subset_univ (insert i S)) (fun j _ _ => lo j)
      rw [sum_insert ne,sum_congr (s₁ := S) rfl (g := fun _ => (1:ℝ))
        (fun j hj => (mem_filter.mp hj).2)] at g
      simpa [add_comm] using g.trans tot
    have lt : S.card < k := by exact_mod_cast (show (S.card : ℝ) < k from by linarith [f.1])
    let u : Sample I k := ⟨insert i S,by rw [card_insert_of_notMem ne]; exact lt⟩
    apply blend (sub_nonneg.mpr (hi i)) (lo i) (by ring) (point_mass s) (point_mass u)
    intro j
    by_cases g : j = i
    · subst j
      simp [bit,s,u,ne]
    have b : bit u j = bit s j := by simp [bit,u,s,g]
    rw [b,e j (fun q => g (small j i q f))]
    ring
  push Not at h
  rw [show p = bit s from funext fun i => e i (h i)]
  exact point_mass s

theorem move (lo : ∀ i, 0 ≤ p i) (hi : ∀ i, p i ≤ 1)
    (tot : ∑ i, p i ≤ k) {i j : I} (f : Fraction p i) (g : Fraction p j) (ne : i ≠ j) :
    let a := min (1-p i) (p j)
    let r := shift p i j a
    0 < a ∧ (∀ l, 0 ≤ r l) ∧ (∀ l, r l ≤ 1) ∧
    (∑ l, r l) ≤ k ∧ (interior r).card < (interior p).card := by
  let a := min (1-p i) (p j)
  let r := shift p i j a
  have ha : 0 < a := lt_min (sub_pos.mpr f.2) g.1
  have l : a ≤ 1-p i := min_le_left _ _
  have t : a ≤ p j := min_le_right _ _
  have x : r i = p i + a := by simp [r,shift,ne]
  have y : r j = p j - a := by simp [r,shift,ne.symm]
  have z (u) (e : u ≠ i) (d : u ≠ j) : r u = p u := by simp [r,shift,e,d]
  change 0 < a ∧ (∀ l, 0 ≤ r l) ∧ (∀ l, r l ≤ 1) ∧
    (∑ l, r l) ≤ k ∧ (interior r).card < (interior p).card
  refine ⟨ha,?_,?_,?_,?_⟩
  · intro u
    by_cases w : u = i
    · subst u; exact x.symm ▸ add_nonneg (lo i) ha.le
    by_cases q : u = j
    · subst u; exact y.symm ▸ sub_nonneg.mpr t
    exact (z u w q).symm ▸ lo u
  · intro u
    by_cases w : u = i
    · subst u; rw [x]; linarith
    by_cases q : u = j
    · subst u; rw [y]; linarith [hi j]
    exact (z u w q).symm ▸ hi u
  · simpa [r,shift,sum_add_distrib,sum_sub_distrib] using tot
  · apply card_lt_card
    constructor
    · intro u hu
      rw [interior,mem_filter] at hu ⊢
      by_cases w : u = i
      · subst u; exact ⟨mem_univ _,f⟩
      by_cases q : u = j
      · subst u; exact ⟨mem_univ _,g⟩
      change u ∈ univ ∧ 0 < r u ∧ r u < 1 at hu
      rwa [z u w q] at hu
    · intro e
      have u : i ∈ interior r := e (mem_filter.mpr ⟨mem_univ _,f⟩)
      have v : j ∈ interior r := e (mem_filter.mpr ⟨mem_univ _,g⟩)
      have l1 := (mem_filter.mp u).2.2
      have l2 := (mem_filter.mp v).2.1
      change r i < 1 at l1
      change 0 < r j at l2
      rw [x] at l1
      rw [y] at l2
      rcases min_choice (1-p i) (p j) with h|h <;> unfold a at * <;> linarith

theorem exact_sample (lo : ∀ i, 0 ≤ p i) (hi : ∀ i, p i ≤ 1) (tot : ∑ i, p i ≤ k) :
    Nonempty (Law p k) := by
  classical
  induction p using WellFounded.induction
    (measure (fun v : I → ℝ => (interior v).card)).wf with
  | h p ih =>
    by_cases h : ∀ i j, Fraction p i → Fraction p j → i = j
    · exact almost_integral lo hi tot h
    push Not at h
    obtain ⟨i,j,f,g,ne⟩ := h
    obtain ⟨ha,l,r,t,d⟩ := move lo hi tot f g ne
    obtain ⟨hb,l',r',t',d'⟩ := move lo hi tot g f ne.symm
    let a := min (1-p i) (p j)
    let b := min (1-p j) (p i)
    change 0 < a at ha
    change 0 < b at hb
    have pos := add_pos ha hb
    apply blend (div_nonneg hb.le pos.le) (div_nonneg ha.le pos.le)
      (by rw [← add_div,add_comm,div_self pos.ne']) (ih _ d l r t) (ih _ d' l' r' t')
    intro u
    change p u = b/(a+b)*shift p i j a u + a/(a+b)*shift p j i b u
    by_cases x : u = i
    · subst u
      simp only [shift,ite_true,ite_eq_right ne,sub_zero,add_zero]
      field_simp
      ring
    by_cases y : u = j
    · subst u
      simp only [shift,ite_true,ite_eq_right ne.symm,sub_zero,add_zero]
      field_simp
      ring
    simp only [shift,ite_eq_right x,ite_eq_right y,add_zero,sub_zero]
    field_simp
    ring

theorem ceiling_sample (lo : ∀ i, 0 ≤ p i) (hi : ∀ i, p i ≤ 1) :
    Nonempty (Law p ⌈∑ i, p i⌉₊) := exact_sample lo hi (Nat.le_ceil _)

end GroupSampling
