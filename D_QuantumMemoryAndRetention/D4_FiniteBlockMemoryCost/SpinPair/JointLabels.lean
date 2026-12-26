import Signals
noncomputable section
namespace GroupSampling
open Finset Module
open scoped InnerProductSpace
variable {G H I J L E : Type} [Fintype G] [DecidableEq G] [Fintype H] [DecidableEq H]
  [Fintype I] [Fintype J] [Fintype L] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {k m : ℕ} {p : G → ℝ} {q : H → ℝ} (P : Law p k) (Q : Law q m)
  (α : I → L → ℂ) (β : J → L → ℂ) (g : I → G) (h : J → H) (U : G → E) (V : H → E)

abbrev Label (G H L : Type) (k m : ℕ) := Sample G k × Sample H m × L

def flipLabel : Label G H L k m ≃ Label H G L m k where
  toFun a := (a.2.1,a.1,a.2.2)
  invFun a := (a.2.1,a.1,a.2.2)
  left_inv _ := rfl
  right_inv _ := rfl

def send (a : Label G H L k m) (i : I) : E :=
  amp P Q α g a.1 a.2.1 a.2.2 i • U (g i)

def Contracting (g : I → G) (U : G → E) : Prop :=
  ∀ x : I → ℂ, ‖∑ i, x i • U (g i)‖^2 ≤ ∑ i, ‖x i‖^2

def SideBound {D : Type} [Fintype D] (M : D → I → E) (r : ℝ) : Prop :=
  ∀ x : I → ℂ, ∑ a, ‖∑ i, x i • M a i‖^2 ≤ r * ∑ i, ‖x i‖^2

theorem side_bound {r : ℝ} (hp : ∀ i, 0 < p (g i))
    (b : ∀ i, ∑ l, ‖α i l‖^2 ≤ r * p (g i)) (c : Contracting g U) :
    SideBound (send P Q α g U) r := by
  let a := fun d : Label G H L k m => amp P Q α g d.1 d.2.1 d.2.2
  intro x
  calc
    _ ≤ ∑ d : Label G H L k m, ∑ i, ‖x i * a d i‖^2 := by
      refine sum_le_sum fun d _ => ?_
      simp only [send,smul_smul]
      exact c (fun i => x i * a d i)
    _ ≤ _ := by
      rw [sum_comm,mul_sum]
      refine sum_le_sum fun i _ => ?_
      simp only [norm_mul,mul_pow,← mul_sum]
      rw [mul_comm r]
      refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
      simp only [a,Fintype.sum_prod_type]
      exact amp_bound P Q α g i (hp i) (b i)

theorem other_bound {r : ℝ} (hq : ∀ j, 0 < q (h j))
    (b : ∀ j, ∑ l, ‖β j l‖^2 ≤ r * q (h j)) (c : Contracting h V) :
    SideBound (fun a : Label G H L k m => send Q P β h V (flipLabel a)) r := by
  intro y
  exact (Equiv.sum_comp flipLabel (fun d => ‖∑ j, y j • send Q P β h V d j‖^2)).le.trans
    (side_bound Q P β h V hq b c y)

omit [Fintype I] [Fintype J] in
theorem cross_identity (i : I) (j : J) (hi : 0 < p (g i)) (hj : 0 < q (h j)) :
    ∑ a : Label G H L k m, ⟪send P Q α g U a i, send Q P β h V (flipLabel a) j⟫_ℂ =
      ⟪U (g i), V (h j)⟫_ℂ * ∑ l, star (α i l) * β j l := by
  rw [← amp_cross P Q α β g h i j hi hj]
  simp only [Fintype.sum_prod_type,mul_sum]
  refine sum_congr rfl fun s _ => sum_congr rfl fun t _ => sum_congr rfl fun l _ => ?_
  simp only [send,flipLabel,Equiv.coe_fn_mk,inner_smul_left,inner_smul_right,
    RCLike.star_def]
  ring

def imageWidth (A : I → E) (B : J → E) :=
  finrank ℂ (Submodule.span ℂ (Set.range A ∪ Set.range B))

omit [Fintype I] [Fintype J] [Fintype L] in
theorem label_width [FiniteDimensional ℂ E] (a : Label G H L k m) :
    imageWidth (send P Q α g U a) (send Q P β h V (flipLabel a)) ≤ k+m := by
  let S := a.1.val
  let T := a.2.1.val
  let f : ↥S ⊕ ↥T → E := Sum.elim (fun i => U i.val) (fun j => V j.val)
  let W := Submodule.span ℂ (Set.range f)
  have le : Submodule.span ℂ (Set.range (send P Q α g U a) ∪
      Set.range (send Q P β h V (flipLabel a))) ≤ W := by
    apply Submodule.span_le.mpr
    rintro x (⟨i,rfl⟩|⟨j,rfl⟩)
    · by_cases e : g i ∈ S
      · exact W.smul_mem _ (Submodule.subset_span ⟨Sum.inl ⟨g i,e⟩,rfl⟩)
      · rw [send,amp_zero P Q α g _ _ _ _ e,zero_smul]
        exact W.zero_mem
    · by_cases e : h j ∈ T
      · exact W.smul_mem _ (Submodule.subset_span ⟨Sum.inr ⟨h j,e⟩,rfl⟩)
      · simp only [send,flipLabel,Equiv.coe_fn_mk,amp_zero Q P β h _ _ _ _ e,zero_smul]
        exact W.zero_mem
  refine (Submodule.finrank_mono le).trans ((finrank_range_le_card f).trans ?_)
  rw [Fintype.card_sum,Fintype.card_coe,Fintype.card_coe]
  exact Nat.add_le_add a.1.property a.2.1.property

end GroupSampling
