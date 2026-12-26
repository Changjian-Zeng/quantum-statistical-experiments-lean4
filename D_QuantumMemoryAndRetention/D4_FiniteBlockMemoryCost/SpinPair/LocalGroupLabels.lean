import WindowWidth

noncomputable section
namespace GroupLocality
open Finset GroupSampling
open scoped InnerProductSpace

variable {E I J D : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [Fintype I] [Fintype J] [Fintype D]
  {S : I → Submodule ℂ E} {T : J → Submodule ℂ E} {X : I → J → ℂ}
  {r t : ℝ} {k m : ℕ}

def LocalRealizes (S : I → Submodule ℂ E) (T : J → Submodule ℂ E)
    (X : I → J → ℂ) (r t : ℝ) (k : ℕ) : Prop :=
  ∃ (n : ℕ) (A : Fin n → I → E) (B : Fin n → J → E),
    SideBound A r ∧ SideBound B t ∧
    (∀ i j, ∑ a, ⟪A a i,B a j⟫_ℂ = X i j) ∧ (∀ a, imageWidth (A a) (B a) ≤ k) ∧
    (∀ a i, A a i ∈ S i) ∧ (∀ a j, B a j ∈ T j)

theorem LocalRealizes.original (h : LocalRealizes S T X r t k) : Realizes E X r t k := by
  obtain ⟨n,A,B,l,u,e,b,_⟩ := h
  exact ⟨n,A,B,l,u,e,b⟩

theorem local_labels (A : D → I → E) (B : D → J → E) (l : SideBound A r) (u : SideBound B t)
    (e : ∀ i j, ∑ a, ⟪A a i,B a j⟫_ℂ = X i j) (b : ∀ a, imageWidth (A a) (B a) ≤ k)
    (s : ∀ a i, A a i ∈ S i) (v : ∀ a j, B a j ∈ T j) :
    LocalRealizes S T X r t k := by
  let f := (Fintype.equivFin D).symm
  refine ⟨_,fun j => A (f j),fun j => B (f j),?_,?_,?_,fun j => b (f j),
    fun j => s (f j),fun j => v (f j)⟩
  · intro x
    exact (f.sum_comp (fun j => ‖∑ i, x i • A j i‖^2)).le.trans (l x)
  · intro x
    exact (f.sum_comp (fun j => ‖∑ i, x i • B j i‖^2)).le.trans (u x)
  intro i j
  exact (f.sum_comp (fun a => ⟪A a i,B a j⟫_ℂ)).trans (e i j)

variable [FiniteDimensional ℂ E] {G H L : Type}
  [Fintype G] [DecidableEq G] [Fintype H] [DecidableEq H] [Fintype L]

theorem local_sampling (α : I → L → ℂ) (β : J → L → ℂ) (g : I → G) (h : J → H)
    (U : G → E) (V : H → E) {a : I → ℝ} {b : J → ℝ}
    (ha : ∀ i, 0 < a i) (ua : ∀ i, a i ≤ 1) (hb : ∀ j, 0 < b j) (ub : ∀ j, b j ≤ 1)
    (hr : 0 ≤ r) (ht : 0 ≤ t)
    (l : ∀ i, ∑ z, ‖α i z‖^2 ≤ r * a i) (l' : ∀ j, ∑ z, ‖β j z‖^2 ≤ t * b j)
    (u : Contracting g U) (v : Contracting h V)
    (su : ∀ i, U (g i) ∈ S i) (sv : ∀ j, V (h j) ∈ T j)
    (bk : ∑ x, load g a x ≤ k) (bm : ∑ x, load h b x ≤ m) :
    LocalRealizes S T (fun i j => ⟪U (g i),V (h j)⟫_ℂ * ∑ z, star (α i z) * β j z)
      r t (k+m) := by
  obtain ⟨lo,hi,le⟩ := load_valid g ha ua
  obtain ⟨lo',hi',le'⟩ := load_valid h hb ub
  obtain ⟨P⟩ := exact_sample lo hi bk
  obtain ⟨Q⟩ := exact_sample lo' hi' bm
  have p (i) := (ha i).trans_le (le i)
  have q (j) := (hb j).trans_le (le' j)
  refine local_labels _ _ (side_bound P Q α g U p
      (fun i => (l i).trans (mul_le_mul_of_nonneg_left (le i) hr)) u)
    (other_bound P Q β h V q (fun j => (l' j).trans (mul_le_mul_of_nonneg_left (le' j) ht)) v)
    (fun i j => cross_identity P Q α β g h U V i j (p i) (q j)) (label_width P Q α β g h U V)
    (fun _ i => (S i).smul_mem _ (su i)) (fun _ j => (T j).smul_mem _ (sv j))

theorem local_average {w : D → ℝ} (hw : ∀ d, 0 ≤ w d) (tot : ∑ d, w d = 1)
    {Y : D → I → J → ℂ} (f : ∀ d, LocalRealizes S T (Y d) r t k) :
    LocalRealizes S T (fun i j => ∑ d, (w d : ℂ) * Y d i j) r t k := by
  unfold LocalRealizes at f
  choose n A B l u e b s v using f
  apply local_labels (stacked w A) (stacked w B) (stack_bound hw tot l) (stack_bound hw tot u)
  · intro i j
    rw [Fintype.sum_sigma]
    refine sum_congr rfl fun d _ => ?_
    rw [← e d,mul_sum]
    refine sum_congr rfl fun a _ => ?_
    simp only [stacked,inner_smul_left,inner_smul_right,Complex.conj_ofReal,
      ← mul_assoc,← sq,← Complex.ofReal_pow,Real.sq_sqrt (hw d)]
  · rintro ⟨d,a⟩
    exact (scaled_width (√(w d) : ℂ) (A d a) (B d a)).trans (b d a)
  · exact fun a i => (S i).smul_mem _ (s a.1 a.2 i)
  exact fun a j => (T j).smul_mem _ (v a.1 a.2 j)

end GroupLocality
