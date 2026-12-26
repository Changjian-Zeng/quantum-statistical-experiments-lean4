import Average
noncomputable section
namespace GroupSampling
open Finset Module
open scoped InnerProductSpace
variable {I J E D L : Type} [Fintype I] [Fintype J] [Fintype L]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [Fintype D] [Nonempty D] {r t : ℝ}
  {G H : D → Type} [∀ d, Fintype (G d)] [∀ d, DecidableEq (G d)]
  [∀ d, Fintype (H d)] [∀ d, DecidableEq (H d)]

def width (g : ∀ d, I → G d) (a : I → ℝ) :=
  ⌈univ.sup' univ_nonempty (fun d => ∑ x, load (g d) a x)⌉₊

theorem load_le_width (g : ∀ d, I → G d) (a : I → ℝ) (d : D) :
    ∑ x, load (g d) a x ≤ width g a := by
  exact (le_sup' (fun z => ∑ x, load (g z) a x) (mem_univ d)).trans (Nat.le_ceil _)

theorem averaged_groups (α : I → L → ℂ) (β : J → L → ℂ)
    (g : ∀ d, I → G d) (h : ∀ d, J → H d)
    (U : ∀ d, G d → E) (V : ∀ d, H d → E)
    {a : I → ℝ} {b : J → ℝ}
    (ha : ∀ i, 0 < a i) (ua : ∀ i, a i ≤ 1) (hb : ∀ j, 0 < b j) (ub : ∀ j, b j ≤ 1)
    (hr : 0 ≤ r) (ht : 0 ≤ t)
    (l : ∀ i, ∑ z, ‖α i z‖^2 ≤ r * a i) (l' : ∀ j, ∑ z, ‖β j z‖^2 ≤ t * b j)
    (u : ∀ d, Contracting (g d) (U d)) (v : ∀ d, Contracting (h d) (V d))
    {w : D → ℝ} (hw : ∀ d, 0 ≤ w d) (tot : ∑ d, w d = 1)
    {X : I → J → ℂ}
    (e : ∀ i j, X i j = (∑ d, (w d : ℂ) * ⟪U d (g d i),V d (h d j)⟫_ℂ) *
        (∑ z, star (α i z) * β j z)) :
    Realizes E X r t (width g a + width h b) := by
  let F := fun d i j => ⟪U d (g d i),V d (h d j)⟫_ℂ * ∑ z, star (α i z) * β j z
  have f (d) : Realizes E (F d) r t (width g a + width h b) :=
    group_sampling α β (g d) (h d) (U d) (V d) ha ua hb ub hr ht l l' (u d) (v d)
      (load_le_width g a d) (load_le_width h b d)
  have eq : X = fun i j => ∑ d, (w d : ℂ) * F d i j := by
    funext i j
    rw [e,sum_mul]
    simp only [F,mul_assoc]
  rw [eq]
  exact average hw tot f

end GroupSampling
