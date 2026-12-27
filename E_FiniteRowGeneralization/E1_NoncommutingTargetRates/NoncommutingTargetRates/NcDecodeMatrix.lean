import NcDecodeBase

namespace NoncommutingTargetRates
open Matrix Finset BlockDiagMemory

variable {m l : ℕ} {U Q D : Type}

scoped notation "BMat" => (fun {A B : Type} [DecidableEq B] (f : A → B) =>
  Matrix.of fun b a => ite (b = f a) (1:ℂ) 0)

variable {A B C E : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype E]
    [DecidableEq A] [DecidableEq B] [DecidableEq C] [DecidableEq E]

omit [Fintype A] in
theorem bmat_gram {f : A → B} (hf : Function.Injective f) :
    (BMat f)ᴴ * BMat f = 1 := by
  ext a b
  simp only [Matrix.mul_apply,conjTranspose_apply,of_apply,mul_ite,mul_one,mul_zero,
    sum_ite_eq',mem_univ,ite_true,Matrix.one_apply]
  simp [hf.eq_iff,eq_comm]

omit [Fintype A] [DecidableEq A] [Fintype C] in
theorem bmat_comp (f : A → B) (g : B → C) :
    BMat g * BMat f = BMat (g ∘ f) := by
  ext a b
  simp [Matrix.mul_apply,mul_ite]

omit [Fintype B] [Fintype E] [DecidableEq A] in
theorem bmat_fixed (g : A → B) (e : E) (X : Matrix A A ℂ) (a b : B) (z : E) :
    (BMat (fun i => (g i,e)) * X * (BMat (fun i => (g i,e)))ᴴ) (a,z) (b,z) =
      if z = e then (BMat g * X * (BMat g)ᴴ) a b else 0 := by
  by_cases hz : z = e <;> simp [Matrix.mul_apply,hz]

omit [DecidableEq A] in
theorem bmat_channel_reverse (f : A → B) (g : B → C × E)
    (hg : Function.Injective g) (i : A → C) (e : E)
    (h : ∀ x, g (f x) = (i x,e)) (X : Matrix A A ℂ) :
    (CPTPMap.ofIsometry (BMat g) (bmat_gram hg)).apply (BMat f * X * (BMat f)ᴴ) =
      BMat i * X * (BMat i)ᴴ := by
  have hh : BMat g * BMat f = BMat (fun a => (i a,e)) :=
    (bmat_comp f g).trans (congrArg (fun k => BMat k) (funext h))
  ext a b
  rw [CPTPMap.ofIsometry_apply]
  have he : BMat g * (BMat f * X * (BMat f)ᴴ) * (BMat g)ᴴ =
      BMat (fun a => (i a,e)) * X * (BMat (fun a => (i a,e)))ᴴ := by
    rw [← hh,conjTranspose_mul]
    simp only [Matrix.mul_assoc]
  simp_rw [he,bmat_fixed]
  simp

theorem bmat_channel_support {g : B → C × E} (hg : Function.Injective g) (p : C → Prop)
    (h : ∀ x, p (g x).1) (X : Matrix B B ℂ) (a b : C) (hah : ¬p a ∨ ¬p b) :
    (CPTPMap.ofIsometry (BMat g) (bmat_gram hg)).apply X a b = 0 := by
  rw [CPTPMap.ofIsometry_apply]
  refine sum_eq_zero fun e _ => ?_
  have hz (c : C) (hc : ¬p c) (x : B) : (c,e) ≠ g x :=
    fun he => hc (by simpa only [← he] using h x)
  rcases hah with ha | hb
  · simp [Matrix.mul_apply,hz a ha]
  · simp [Matrix.mul_apply,hz b hb]

end NoncommutingTargetRates
