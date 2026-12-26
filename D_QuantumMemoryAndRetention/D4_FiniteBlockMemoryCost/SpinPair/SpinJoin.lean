import SpinCut
import SpinScaling

noncomputable section
namespace SpinLattice.Cut
open QuantumCommon SpinGrouped Real GroupScales
set_option maxHeartbeats 2500000

variable {n m : ℕ} {p q c s L β C ε κ d : ℝ}
  (e : Cut n p L) (f : Cut n q L)

def Far (c s β C : ℝ) (m : ℕ) : Prop :=
  ∀ (b : Block n) (i j : Level (n:=n) b),
    retained p L (place b i) → retained q L (place b j) →
    (i ∉ Set.range (e.point b) ∨ j ∉ Set.range (f.point b)) →
    let A := AngleCircle.entry c s (n-2*b.val) i.val j.val
    let B := AngleCircle.entry c s (m-2*rescale n m b.val)
      (rescale n m i.val) (rescale n m j.val)
    A ≠ 0 → B ≠ 0 ∧ |A/B| ≤ factor (2*β) C ((n-m:ℕ):ℝ)

theorem scaled_entry (c s : ℝ) (b : Block n) (i j : Level (n:=n) b) :
    spinTurn c s m (scale m (place b i)) (scale m (place b j)) =
    (AngleCircle.entry c s (m-2*rescale n m b.val)
      (rescale n m i.val) (rescale n m j.val) : ℂ) := by
  exact entry c s (scale m (place b i)).1 (scale m (place b i)).2 (scale m (place b j)).2

def residual (c s : ℝ) (m : ℕ) := remainder c s e.embed f.embed
  (scale m ∘ e.embed) (scale m ∘ f.embed) (e.core f c s)

theorem residual_bound (far : e.Far f c s β C m) (x : e.Domain) (y : f.Domain)
    (ne : spinTurn c s n (e.embed x) (f.embed y) ≠ e.core f c s x y) :
    spinTurn c s m (scale m (e.embed x)) (scale m (f.embed y)) ≠ 0 ∧
    ‖e.residual f c s m x y‖ ≤ factor (2*β) C ((n-m:ℕ):ℝ) := by
  obtain ⟨b,i,j,h,k,r,o⟩ := e.separate f x y ne
  have u := e.mem x
  have v := f.mem y
  rw [h] at u
  rw [k] at v
  rw [h,k,r,entry] at ne
  obtain ⟨t,l⟩ := far b i j u v o (fun a => ne (by rw [a,Complex.ofReal_zero]))
  rw [h,k,scaled_entry]
  refine ⟨Complex.ofReal_ne_zero.mpr t,?_⟩
  simp only [residual,remainder,Function.comp_apply,h,k,r,sub_zero,entry,scaled_entry,
    ← Complex.ofReal_div,Complex.norm_real,Real.norm_eq_abs]
  exact l

def Near (c s κ ε β C : ℝ) (m : ℕ) : Prop :=
  let d := ((n-m:ℕ):ℝ)
  ∀ b, Panel p q c s κ ε n d (share β C d (e.count b)) (share β C d (f.count b)) m
    (weight p ∘ (place b ∘ e.point b)) (weight q ∘ (place b ∘ f.point b)) (e.corner f c s b)

theorem select (hp : 0 < p) (hp' : p < 1/2) (hq : 0 < q) (hq' : q < 1/2)
    (hm : 0 < m) (hmn : m ≤ n) (hC : 0 ≤ C)
    (hd : 1 + log (n:ℝ) ≤ β*((n-m:ℕ):ℝ))
    (near : e.Near f c s κ ε β C m) (far : e.Far f c s β C m) :
    Selection p q c s κ ε β C L n m := by
  have h (x : e.Domain) (y : f.Domain) :
      ‖e.residual f c s m x y‖ ≤ factor (2*β) C ((n-m:ℕ):ℝ) := by
    by_cases j : spinTurn c s n (e.embed x) (f.embed y) = e.core f c s x y
    · simp only [residual,remainder,j,sub_self,zero_div,norm_zero]
      exact mul_nonneg hC (exp_pos _).le
    exact (e.residual_bound f far x y j).2
  exact ⟨Block n,inferInstance,inferInstance,e.count,f.count,e.tail,f.tail,inferInstance,
    inferInstance,e.embed,f.embed,scale m ∘ e.embed,scale m ∘ f.embed,near,
    fun x y l => (e.residual_bound f far x y l).1,e.covers,f.covers,
    scale_cells e.embed _ hp hp' hm hmn hd h,
    scale_cells f.embed (fun j i => e.residual f c s m i j) hq hq' hm hmn hd (fun j i => h i j)⟩

end SpinLattice.Cut
