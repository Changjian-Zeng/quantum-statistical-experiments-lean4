import LocalGroupLabels

noncomputable section
namespace GroupLocality
open Finset GroupSampling GroupDifference
open scoped InnerProductSpace

variable {I J E D L : Type} [Fintype I] [Fintype J] [Fintype L]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [Fintype D] [Nonempty D] {r t : ℝ}
  {G H : D → Type} [∀ d, Fintype (G d)] [∀ d, DecidableEq (G d)]
  [∀ d, Fintype (H d)] [∀ d, DecidableEq (H d)]

theorem local_tables {S : I → Submodule ℂ E} {T : J → Submodule ℂ E}
    (α : I → L → ℂ) (β : J → L → ℂ) (g : ∀ d, I → G d) (h : ∀ d, J → H d)
    (U : ∀ d, G d → E) (V : ∀ d, H d → E) {a : I → ℝ} {b : J → ℝ}
    (ha : ∀ i, 0 < a i) (ua : ∀ i, a i ≤ 1) (hb : ∀ j, 0 < b j) (ub : ∀ j, b j ≤ 1)
    (hr : 0 ≤ r) (ht : 0 ≤ t)
    (l : ∀ i, ∑ z, ‖α i z‖^2 ≤ r * a i) (l' : ∀ j, ∑ z, ‖β j z‖^2 ≤ t * b j)
    (u : ∀ d, Contracting (g d) (U d)) (v : ∀ d, Contracting (h d) (V d))
    (su : ∀ d i, U d (g d i) ∈ S i) (sv : ∀ d j, V d (h d j) ∈ T j)
    {w : D → ℝ} (hw : ∀ d, 0 ≤ w d) (tot : ∑ d, w d = 1)
    {X : I → J → ℂ}
    (e : ∀ i j, X i j = (∑ d, (w d : ℂ) * ⟪U d (g d i),V d (h d j)⟫_ℂ) *
        (∑ z, star (α i z) * β j z)) :
    LocalRealizes S T X r t (width g a + width h b) := by
  let F := fun d i j => ⟪U d (g d i),V d (h d j)⟫_ℂ * ∑ z, star (α i z) * β j z
  have f (d) : LocalRealizes S T (F d) r t (width g a + width h b) :=
    local_sampling α β (g d) (h d) (U d) (V d) ha ua hb ub hr ht l l' (u d) (v d)
      (su d) (sv d) (load_le_width g a d) (load_le_width h b d)
  have eq : X = fun i j => ∑ d, (w d : ℂ) * F d i j := by
    funext i j
    rw [e,sum_mul]
    simp only [F,mul_assoc]
  rw [eq]
  exact local_average hw tot f

variable {m n : ℕ} [NeZero m] [NeZero n]
  {S : Fin m → Submodule ℂ E} {T : Fin n → Submodule ℂ E}
  (g : ∀ d, Fin m → G d) (h : ∀ d, Fin n → H d)
  (U : ∀ d, G d → E) (V : ∀ d, H d → E)
  {w : D → ℝ} {R : Fin m → Fin n → ℝ} {X : Fin m → Fin n → ℂ}

theorem local_difference (mix : ∀ i j, 0 ≤ mixed R i j)
    (a : ∀ i, 0 < R i 0) (b : ∀ j, 0 < R 0 j) (lo : R 0 0 ≤ r)
    (u : ∀ d, Contracting (g d) (U d)) (v : ∀ d, Contracting (h d) (V d))
    (su : ∀ d i, U d (g d i) ∈ S i) (sv : ∀ d j, V d (h d j) ∈ T j)
    (hw : ∀ z, 0 ≤ w z) (tot : ∑ z, w z = 1)
    (e : ∀ i j, X i j = jointAverage g h U V w i j * R i j) :
    LocalRealizes S T X r r (cornerWidth g h R r) := by
  have hr := (a 0).trans_le lo
  refine local_tables (rowRoot R) (colRoot R) g h U V
    (a := fun i => R i 0 / r) (b := fun j => R 0 j / r)
    (fun i => div_pos (a i) hr) ?_ (fun j => div_pos (b j) hr) ?_
    hr.le hr.le ?_ ?_ u v su sv hw tot ?_
  · intro i
    exact (div_le_one hr).mpr ((piece_antitone mix (Fin.zero_le i) le_rfl).trans lo)
  · intro j
    exact (div_le_one hr).mpr ((piece_antitone mix le_rfl (Fin.zero_le j)).trans lo)
  · intro i
    rw [row_norm mix i]
    exact le_of_eq (by field_simp)
  · intro j
    rw [col_norm mix j]
    exact le_of_eq (by field_simp)
  · intro i j
    rw [root_pair mix i j]
    exact e i j

end GroupLocality
