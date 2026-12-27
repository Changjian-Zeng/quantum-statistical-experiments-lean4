import ChDivide

namespace ChebyshevSelector
open Polynomial Finset Real
variable {m K L s n : ℕ}

structure Smooth (m L d : ℕ) (c : ℕ → ℝ[X]) : Prop where
  total : ∑ s ∈ range (L+1), BinPoly s * c s = 1
  pos : ∀ s ≤ L, ∀ t : ℝ, s ≤ t → t ≤ m → 0 ≤ (c s).eval t
  deg : ∀ s ≤ L, (c s).natDegree ≤ d

structure FilterPair (m : ℕ) (f g : ℝ[X]) : Prop where
  bound : ∀ x : ℝ, 0 ≤ x → x ≤ m → |f.eval x| ≤ 1
  mul : 1 - f^2 = X*g
  pos : ∀ x : ℝ, 0 ≤ x → x ≤ m → 0 ≤ g.eval x
  deg : g.natDegree ≤ 2*f.natDegree

theorem filter_pair {f : ℝ[X]} (hm : 0 < m) (he : f.eval 0 = 1)
    (hb : ∀ x : ℝ, 0 ≤ x → x ≤ m → |f.eval x| ≤ 1) :
    ∃ g : ℝ[X], FilterPair m f g := by
  have hv : X ∣ 1 - f^2 := X_dvd_iff.mpr (by
    rw [coeff_zero_eq_eval_zero,eval_sub,eval_one,eval_pow,he,one_pow,sub_self])
  obtain ⟨g,hg⟩ := hv
  refine ⟨g,hb,hg,?_,?_⟩
  · have h : Set.Ioc (0:ℝ) m ⊆ {x | 0 ≤ g.eval x} := by
      intro x hx
      have hk := congrArg (Polynomial.eval x) hg
      rw [eval_sub,eval_one,eval_pow,eval_mul,eval_X] at hk
      have hv' := abs_le.mp (hb x hx.1.le hx.2)
      exact nonneg_of_mul_nonneg_right (by rw [← hk]; nlinarith [hv'.1,hv'.2]) hx.1
    have hc := closure_minimal h (isClosed_le continuous_const (Polynomial.continuous g))
    rw [closure_Ioc (by positivity : (0:ℝ) ≠ m)] at hc
    exact fun _ hl hu => hc ⟨hl,hu⟩
  · by_cases hz : g = 0
    · simp [hz]
    have hh : g.natDegree ≤ (1-f^2).natDegree := natDegree_le_of_dvd
      ⟨X,hg.trans (mul_comm _ _)⟩ (by rw [hg]; exact mul_ne_zero X_ne_zero hz)
    exact hh.trans ((natDegree_sub_le _ _).trans (by simp [natDegree_pow]))

scoped notation "Stay" => (fun (L : ℕ) (f : ℝ[X]) (s : ℕ) =>
  ite (s < L) ((Polynomial.comp f (Polynomial.X - Polynomial.C (s:ℝ)))^2) 1)
scoped notation "MoveTo" => (fun (c : ℕ → ℝ[X]) (g : ℝ[X]) (s : ℕ) =>
  c s * Polynomial.C ((s:ℝ)+1) * Polynomial.comp g (Polynomial.X - Polynomial.C (s:ℝ)))
scoped notation "After" => (fun (L : ℕ) (c : ℕ → ℝ[X]) (f g : ℝ[X]) (s : ℕ) =>
  c s * Stay L f s + Nat.casesOn (motive := fun _ => ℝ[X]) s (0 : ℝ[X]) (MoveTo c g))

variable {f g : ℝ[X]} {c : ℕ → ℝ[X]} {d : ℕ}
theorem move_identity (c : ℕ → ℝ[X]) (hf : FilterPair m f g) (hs : s < L) :
    BinPoly (s+1) * MoveTo c g s =
      BinPoly s * c s * (1 - Stay L f s) := by
  have h := congrArg (fun z : ℝ[X] => z.comp (X - C (s:ℝ))) hf.mul
  simp only [sub_comp,one_comp,pow_comp,mul_comp,X_comp] at h
  rw [show Stay L f s = (f.comp (X - C (s:ℝ)))^2 from ite_eq_left hs,h]
  calc
    _ = (BinPoly (s+1) * C ((s:ℝ)+1)) * c s * g.comp (X - C (s:ℝ)) := by ring
    _ = _ := by rw [bin_step]; ring

theorem step_total (h : Smooth m L d c) (hf : FilterPair m f g) :
    ∑ i ∈ range (L+1), BinPoly i * After L c f g i = 1 := by
  have he (i : ℕ) (hi : i ∈ range L) :
      BinPoly i * (c i * Stay L f i) + BinPoly (i+1) * MoveTo c g i = BinPoly i * c i := by
    rw [move_identity c hf (mem_range.mp hi)]
    ring
  simp only [mul_add,sum_add_distrib]
  rw [sum_range_succ,sum_range_succ' (fun i => BinPoly i *
    Nat.casesOn (motive := fun _ => ℝ[X]) i (0 : ℝ[X]) (MoveTo c g))]
  rw [show Nat.casesOn (motive := fun _ => ℝ[X]) 0 (0 : ℝ[X]) (MoveTo c g) = 0 from rfl,
    mul_zero,add_zero]
  rw [add_right_comm,← sum_add_distrib,sum_congr rfl he]
  simpa only [show Stay L f L = 1 from ite_eq_right (lt_irrefl _),mul_one,← sum_range_succ]
    using h.total

theorem step_pos (h : Smooth m L d c) (hf : FilterPair m f g) (hs : s ≤ L)
    {t : ℝ} (ht : s ≤ t) (hu : t ≤ m) : 0 ≤ (After L c f g s).eval t := by
  rw [eval_add,eval_mul]
  refine add_nonneg (mul_nonneg (h.pos s hs t ht hu) ?_) ?_
  · dsimp only
    split
    · rw [eval_pow]; exact sq_nonneg _
    · rw [eval_one]; exact zero_le_one
  cases s with
  | zero => simp
  | succ i =>
    have hl : (i:ℝ) ≤ t := (Nat.cast_le.mpr (Nat.le_succ i)).trans ht
    dsimp only
    rw [eval_mul,eval_mul,eval_C,eval_comp,eval_sub,eval_X,eval_C]
    exact mul_nonneg (mul_nonneg (h.pos i (by omega) t hl hu) (by positivity))
      (hf.pos _ (by linarith) (by linarith))

theorem step_good (h : Smooth m L d c) (hf : FilterPair m f g)
    {j : ℕ} (hj : f.natDegree ≤ j) :
    Smooth m L (d+2*j) (After L c f g) := by
  refine ⟨step_total h hf,fun _ hs _ ht hu => step_pos h hf hs ht hu,?_⟩
  intro s hs
  refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
  · refine natDegree_mul_le.trans (Nat.add_le_add (h.deg _ hs) ?_)
    dsimp only
    split
    · simp only [natDegree_pow,natDegree_comp,natDegree_X_sub_C,mul_one]; omega
    · simp
  cases s with
  | zero => simp
  | succ i =>
    dsimp only
    refine natDegree_mul_le.trans (Nat.add_le_add
      (natDegree_mul_le.trans (by simpa only [natDegree_C,add_zero] using h.deg i (by omega))) ?_)
    rw [natDegree_comp,natDegree_X_sub_C,mul_one]
    exact hf.deg.trans (by omega)

end ChebyshevSelector
