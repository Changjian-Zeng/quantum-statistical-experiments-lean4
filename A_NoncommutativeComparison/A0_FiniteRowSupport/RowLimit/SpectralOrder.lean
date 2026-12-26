import SpectralSupport
import Mathlib.Basic.ENNReal.Operations
import Mathlib.Basic.ENNReal.Inv

noncomputable section
namespace ListSpectrum
open scoped ENNReal
set_option maxHeartbeats 1000000

variable {M : Type*} [AddCommMonoid M] [Preorder M]

def scaleSet (u x : M) : Set ℝ :=
  {r | ∃ n m : ℕ, 0 < n ∧ n • x ≤ m • u ∧ r = (m:ℝ)/n}

def height (u x : M) : ℝ := sInf (scaleSet u x)

def Universal (u : M) : Prop := ∀ x : M, ∃ n : ℕ, x ≤ n • u

def Tests (u : M) :=
  {f : M → ℝ // Gauge f ∧ f u = 1 ∧ ∀ x y, f (x+y) = f x + f y}

def envelope (u y : M) := ⨆ f : Tests u, ENNReal.ofReal (f.val y)

variable {u : M}

theorem scale_nonneg (u x : M) : ∀ r ∈ scaleSet u x, 0 ≤ r := by
  rintro _ ⟨n,m,_,_,rfl⟩
  positivity

theorem scale_bounded (u x : M) : BddBelow (scaleSet u x) := ⟨0,scale_nonneg _ _⟩

theorem height_le {n m : ℕ} {x : M} (hn : 0 < n) (he : n • x ≤ m • u) :
    height u x ≤ (m:ℝ)/n :=
  csInf_le (scale_bounded _ _) ⟨n,m,hn,he,rfl⟩

variable (hu : Universal u)
include hu

theorem scale_nonempty (x : M) : (scaleSet u x).Nonempty := by
  obtain ⟨n,hn⟩ := hu x
  exact ⟨_,1,n,Nat.zero_lt_one,by simpa using hn,rfl⟩

theorem height_pos (x : M) : 0 ≤ height u x :=
  le_csInf (scale_nonempty hu x) (scale_nonneg u x)

theorem test_le {g : M → ℝ} (hg : Gauge g) (unit : g u = 1) (x : M) :
    g x ≤ height u x := by
  refine le_csInf (scale_nonempty hu x) ?_
  rintro _ ⟨n,m,hn,eq,rfl⟩
  rw [le_div_iff₀ (by positivity),mul_comm]
  simpa only [hg.scale,unit,mul_one] using hg.mono eq

variable [AddLeftMono M]

theorem height_sub (x y : M) : height u (x+y) ≤ height u x + height u y := by
  rw [← sub_le_iff_le_add]
  refine le_csInf (scale_nonempty hu x) ?_
  rintro _ ⟨n,m,hn,hx,rfl⟩
  rw [sub_le_iff_le_add,← sub_le_iff_le_add']
  refine le_csInf (scale_nonempty hu y) ?_
  rintro _ ⟨a,b,ha,hy,rfl⟩
  have e : (a*n) • (x+y) ≤ (a*m+n*b) • u := by
    rw [smul_add,add_smul,show (a*n) • y = n • (a • y) by rw [Nat.mul_comm,mul_smul],
      mul_smul,mul_smul,mul_smul]
    exact add_le_add (nsmul_le_nsmul_right hx a) (nsmul_le_nsmul_right hy n)
  rw [sub_le_iff_le_add']
  refine (height_le (Nat.mul_pos ha hn) e).trans_eq ?_
  push_cast
  field_simp

theorem height_scale (k : ℕ) (x : M) : height u (k • x) = k*height u x := by
  apply le_antisymm
  · induction k with
    | zero =>
      rw [zero_smul,Nat.cast_zero,zero_mul]
      exact (height_le (x := 0) (u := u) (m := 0) Nat.zero_lt_one
        (by simp)).trans_eq (by simp)
    | succ n ih =>
      rw [succ_nsmul,Nat.cast_add,Nat.cast_one,add_mul,one_mul]
      exact (height_sub hu _ _).trans (add_le_add_left ih _)
  refine le_csInf (scale_nonempty hu _) ?_
  rintro _ ⟨n,m,hn,h,rfl⟩
  rcases Nat.eq_zero_or_pos k with rfl|hk
  · simp; positivity
  rw [← mul_smul] at h
  have h' := height_le (Nat.mul_pos hn hk) h
  rw [Nat.cast_mul,le_div_iff₀ (by positivity)] at h'
  rw [le_div_iff₀ (by positivity)]
  exact le_trans (le_of_eq (by ring)) h'

theorem height_gauge : Gauge (height u) := by
  refine ⟨height_pos hu,?_,height_sub hu,height_scale hu⟩
  intro x y h
  refine le_csInf (scale_nonempty hu y) ?_
  rintro _ ⟨n,m,hn,he,rfl⟩
  exact height_le hn ((nsmul_le_nsmul_right h n).trans he)

end ListSpectrum

#print axioms ListSpectrum.scaleSet
#print axioms ListSpectrum.height
#print axioms ListSpectrum.Universal
#print axioms ListSpectrum.Tests
#print axioms ListSpectrum.envelope
#print axioms ListSpectrum.scale_nonneg
#print axioms ListSpectrum.scale_bounded
#print axioms ListSpectrum.height_le
#print axioms ListSpectrum.scale_nonempty
#print axioms ListSpectrum.height_pos
#print axioms ListSpectrum.test_le
#print axioms ListSpectrum.height_sub
#print axioms ListSpectrum.height_scale
#print axioms ListSpectrum.height_gauge
