import JointLabels
noncomputable section
namespace GroupSampling
open Finset Module
open scoped InnerProductSpace
variable {G H I J L E D : Type} [Fintype G] [DecidableEq G] [Fintype H] [DecidableEq H]
  [Fintype I] [Fintype J] [Fintype L] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [Fintype D] {k m : ℕ} {r t : ℝ} {X : I → J → ℂ}

def Realizes (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (X : I → J → ℂ) (r t : ℝ) (k : ℕ) :=
  ∃ (n : ℕ) (A : Fin n → I → E) (B : Fin n → J → E),
    SideBound A r ∧ SideBound B t ∧
    (∀ i j, ∑ a, ⟪A a i,B a j⟫_ℂ = X i j) ∧ ∀ a, imageWidth (A a) (B a) ≤ k

theorem package (A : D → I → E) (B : D → J → E) (l : SideBound A r) (u : SideBound B t)
    (e : ∀ i j, ∑ a, ⟪A a i,B a j⟫_ℂ = X i j) (b : ∀ a, imageWidth (A a) (B a) ≤ k) :
    Realizes E X r t k := by
  let f := (Fintype.equivFin D).symm
  refine ⟨_,fun j => A (f j),fun j => B (f j),?_,?_,?_,fun j => b (f j)⟩
  · intro x
    exact (f.sum_comp (fun j => ‖∑ i, x i • A j i‖^2)).le.trans (l x)
  · intro x
    exact (f.sum_comp (fun j => ‖∑ i, x i • B j i‖^2)).le.trans (u x)
  intro i j
  exact (f.sum_comp (fun a => ⟪A a i,B a j⟫_ℂ)).trans (e i j)

def load (g : I → G) (a : I → ℝ) (x : G) :=
  let s := univ.filter (fun i => g i = x)
  if h : s.Nonempty then s.sup' h a else 0

omit [Fintype G] in
theorem load_valid (g : I → G) {a : I → ℝ} (ha : ∀ i, 0 < a i) (ua : ∀ i, a i ≤ 1) :
    (∀ x, 0 ≤ load g a x) ∧ (∀ x, load g a x ≤ 1) ∧ ∀ i, a i ≤ load g a (g i) := by
  unfold load
  dsimp only
  constructor
  · intro x
    split
    · rename_i h
      obtain ⟨i,hi⟩ := h
      exact (ha i).le.trans (le_sup' a hi)
    exact le_rfl
  constructor
  · intro x
    split
    · exact sup'_le _ _ (fun i _ => ua i)
    exact zero_le_one
  intro i
  have h : i ∈ univ.filter (fun j => g j = g i) := mem_filter.mpr ⟨mem_univ _,rfl⟩
  rw [dite_eq_left (show (univ.filter (fun j => g j = g i)).Nonempty from ⟨i,h⟩)]
  exact le_sup' a h

variable [FiniteDimensional ℂ E]

theorem group_sampling (α : I → L → ℂ) (β : J → L → ℂ) (g : I → G) (h : J → H)
    (U : G → E) (V : H → E) {a : I → ℝ} {b : J → ℝ}
    (ha : ∀ i, 0 < a i) (ua : ∀ i, a i ≤ 1) (hb : ∀ j, 0 < b j) (ub : ∀ j, b j ≤ 1)
    (hr : 0 ≤ r) (ht : 0 ≤ t)
    (l : ∀ i, ∑ z, ‖α i z‖^2 ≤ r * a i) (l' : ∀ j, ∑ z, ‖β j z‖^2 ≤ t * b j)
    (u : Contracting g U) (v : Contracting h V)
    (bk : ∑ x, load g a x ≤ k) (bm : ∑ x, load h b x ≤ m) :
    Realizes E (fun i j => ⟪U (g i),V (h j)⟫_ℂ * ∑ z, star (α i z) * β j z) r t (k+m) := by
  obtain ⟨lo,hi,le⟩ := load_valid g ha ua
  obtain ⟨lo',hi',le'⟩ := load_valid h hb ub
  obtain ⟨P⟩ := exact_sample lo hi bk
  obtain ⟨Q⟩ := exact_sample lo' hi' bm
  have p (i) := (ha i).trans_le (le i)
  have q (j) := (hb j).trans_le (le' j)
  exact package _ _ (side_bound P Q α g U p
      (fun i => (l i).trans (mul_le_mul_of_nonneg_left (le i) hr)) u)
    (other_bound P Q β h V q (fun j => (l' j).trans (mul_le_mul_of_nonneg_left (le' j) ht)) v)
    (fun i j => cross_identity P Q α β g h U V i j (p i) (q j)) (label_width P Q α β g h U V)

theorem group_ceiling (α : I → L → ℂ) (β : J → L → ℂ) (g : I → G) (h : J → H)
    (U : G → E) (V : H → E) {a : I → ℝ} {b : J → ℝ}
    (ha : ∀ i, 0 < a i) (ua : ∀ i, a i ≤ 1) (hb : ∀ j, 0 < b j) (ub : ∀ j, b j ≤ 1)
    (hr : 0 ≤ r) (ht : 0 ≤ t)
    (l : ∀ i, ∑ z, ‖α i z‖^2 ≤ r * a i) (l' : ∀ j, ∑ z, ‖β j z‖^2 ≤ t * b j)
    (u : Contracting g U) (v : Contracting h V) :
    Realizes E (fun i j => ⟪U (g i),V (h j)⟫_ℂ * ∑ z, star (α i z) * β j z) r t
      (⌈∑ x, load g a x⌉₊ + ⌈∑ x, load h b x⌉₊) :=
  group_sampling α β g h U V ha ua hb ub hr ht l l' u v (Nat.le_ceil _) (Nat.le_ceil _)

end GroupSampling
