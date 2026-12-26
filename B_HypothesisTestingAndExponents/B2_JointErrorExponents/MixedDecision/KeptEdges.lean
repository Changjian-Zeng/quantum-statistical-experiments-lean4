import KeptColumns

noncomputable section
namespace MultipleDecisions
open Matrix BlockDiagMemory Real
open scoped ComplexOrder MatrixOrder

variable {I H A : Type} [Fintype I] [LinearOrder I] [Fintype H] [DecidableEq H]
  [Fintype A] [DecidableEq A]

def endpoint (e : Edge I) (b : Bool) := if b then e.val.2 else e.val.1

abbrev Selected (g : A → I) (e : Edge I) := {a : A // g a = e.val.1 ∨ g a = e.val.2}

def restrictedColumns (V : Matrix H A ℂ) (g : A → I) (e : Edge I) :=
  V.submatrix id (Subtype.val : Selected g e → A)

def side (g : A → I) (e : Edge I) (a : Selected g e) : Bool :=
  if g a.val = e.val.1 then false else true

omit [Fintype A] [DecidableEq A] [Fintype I] in
theorem side_spec (g : A → I) (e : Edge I) (a : Selected g e) :
    endpoint e (side g e a) = g a.val := by
  rcases a.property with h|h
  · simp [side,h,endpoint]
  simp [side,h,endpoint,e.property.ne']

omit [Fintype I] in
theorem endpoint_injective (e : Edge I) : Function.Injective (endpoint e) := by
  intro a b
  cases a <;> cases b <;> simp [endpoint,e.property.ne,e.property.ne']

omit [Fintype I] [DecidableEq A] [DecidableEq H] [Fintype A] in
theorem restricted_entry (V : Matrix H A ℂ) (g : A → I) (e : Edge I)
    (a b : Selected g e) :
    ((restrictedColumns V g e)ᴴ * restrictedColumns V g e) a b =
      (Vᴴ * V) a.val b.val := by
  simp only [Matrix.mul_apply,conjTranspose_apply,restrictedColumns,submatrix_apply,id]

theorem subset_sum {M : Type} [AddCommMonoid M] {B : Type} [Fintype B]
    (P : B → Prop) [DecidablePred P] (f : B → M) :
    (∑ b : Subtype P, f b.val) = ∑ b, if P b then f b else 0 := by
  rw [← Finset.sum_filter,Finset.sum_subtype _ (p := P) (by simp)]

omit [Fintype I] [DecidableEq H] [Fintype H] in
theorem restricted_part (V : Matrix H A ℂ) (g : A → I) (e : Edge I) (v : A → ℝ)
    (b : Bool) :
    spectralPart (restrictedColumns V g e) (side g e) (fun a => v a.val) b =
      spectralPart V g v (endpoint e b) := by
  ext i j
  rw [spectralPart,spectralPart,Matrix.mul_apply,Matrix.mul_apply]
  simp only [Matrix.mul_diagonal,conjTranspose_apply,
    restrictedColumns,submatrix_apply,id]
  have he (a : Selected g e) : side g e a = b ↔ g a.val = endpoint e b := by
    rw [← side_spec g e a,(endpoint_injective e).eq_iff]
  simp only [he]
  let k := fun a => V i a * (if g a = endpoint e b then (v a : ℂ) else 0) * star (V j a)
  change (∑ a : Selected g e, k a.val) = ∑ a, k a
  rw [subset_sum _ k]
  refine Finset.sum_congr rfl fun a _ => ?_
  split
  · rfl
  next hn =>
    have ha : g a ≠ endpoint e b := by
      cases b <;> simp [endpoint,(not_or.mp hn).1,(not_or.mp hn).2]
    simp [k,ha]

variable {X : I → Mat H} {w : I → ℝ} {V : Matrix H A ℂ} {g : A → I}
  {v : A → ℝ} {Q : I → Mat H}

omit [Fintype I] [DecidableEq H] in
theorem restricted_retains (h : Retains X w V g v Q) (e : Edge I) :
    Retains (binary X e) (w ∘ endpoint e) (restrictedColumns V g e)
      (side g e) (fun a => v a.val) (Q ∘ endpoint e) := by
  have eq (b : Bool) : binary X e b = X (endpoint e b) := by cases b <;> rfl
  refine ⟨fun b => by rw [eq]; exact h.state _,fun _ => h.weights _,?_,
    fun _ => h.pos _,fun _ => h.rest _,?_⟩
  · intro a b hab
    have h1 : g a.val = g b.val := by rw [← side_spec g e a,← side_spec g e b,hab]
    rw [restricted_entry,h.normalized _ _ h1]
    simp [Subtype.val_inj]
  intro b
  rw [eq,Function.comp_apply,Function.comp_apply,restricted_part,h.decomposition]

theorem binary_identity (X : I → Mat H) (w : I → ℝ) (e : Edge I) :
    optimum (weighted w) (edgeError X e) =
      optimum (weighted (w ∘ endpoint e)) (error (binary X e)) := by
  unfold optimum
  congr 1
  funext M
  let r := error (binary X e) M
  change weighted w (place e r) = weighted (w ∘ endpoint e) r
  unfold weighted
  have hp (i : I) : w i * place e r i =
      (if i = e.val.1 then w i * r false else 0) +
      (if i = e.val.2 then w i * r true else 0) := by
    by_cases a : i = e.val.1
    · simp [place,a,e.property.ne]
    by_cases b : i = e.val.2 <;> simp [place,a,b,e.property.ne']
  simp only [hp,Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.mem_univ,↓reduceIte,
    Fintype.sum_bool,Function.comp_apply,endpoint]
  simp [add_comm]

end MultipleDecisions
