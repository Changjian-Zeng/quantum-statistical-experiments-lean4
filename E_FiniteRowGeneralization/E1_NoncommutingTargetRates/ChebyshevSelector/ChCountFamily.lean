import ChCountBlend
import ChCountCancel
import ChDivide

namespace ChebyshevSelector
open Polynomial Real Finset

variable {D : Type*} [DecidableEq D] {m K L g : ℕ} {c : ℕ → ℝ[X]}
  {w : ℕ → ℕ → ℝ[X]} {b r : ℝ}

structure CountFamily (m K L g : ℕ) (c : ℕ → ℝ[X]) (w : ℕ → ℕ → ℝ[X]) : Prop where
  sel : Selector m K L c
  pos : 0 < K
  size : 2*K ≤ m
  gap : L+g ≤ K
  degree : ∀ s < L, ∀ q, 1 ≤ q → q ≤ g → (w s q).natDegree ≤ K + (c s).natDegree
  poly : ∀ s < L, ∀ q, 1 ≤ q → q ≤ g → ∀ t : ℝ,
    (BinPoly (K-(s+q))).eval (t-(s+q:ℕ)) * (w s q).eval t =
      (m.choose K : ℝ) * (SelectP m K).eval t * (c s).eval t
  law : ∀ s < L, ∀ q, 1 ≤ q → q ≤ g → ∀ t : ℕ, s+q ≤ t →
    ((t-(s+q)).choose (K-(s+q)) : ℝ) * (w s q).eval (t:ℝ) =
      (m.choose K : ℝ) * (SelectP m K).eval (t:ℝ) * (c s).eval (t:ℝ)
  bound : ∀ s < L, ∀ q, 1 ≤ q → q ≤ g → ∀ t : ℝ, K ≤ t → t ≤ m →
    0 ≤ (w s q).eval t ∧ |(w s q).eval t| ≤ 2 * exp (-19 * K * ScaleLog m K)

theorem count_family (h : Selector m K L c) (hK : 0 < K) (hm : 2*K ≤ m) (hg : L+g ≤ K) :
    ∃ w : ℕ → ℕ → ℝ[X], CountFamily m K L g c w := by
  choose! w hd he hn hb using fun s (hs : s < L) q (hq : 1 ≤ q) (hg' : q ≤ g) =>
    divide_selected h hK hm hs (by omega : s < s+q) (by omega)
  exact ⟨w,h,hK,hm,hg,hd,he,hn,hb⟩

theorem CountFamily.convex (h : CountFamily m K L g c w) {J : Finset D} (hj : J.card = K)
    (hb : b ≤ K) (hr : r ≤ 1) :
    CountConvex (countPairs J L g) K m b (exp (-r * K / 8))
      (fun d => w d.1.card d.2.card) := by
  apply count_convex _ _ h.pos (by have := h.size; omega)
    (by rw [← hj]; exact count_bound J L g) hb hr
  intro d hd t ht htm
  obtain ⟨_,_,hs,hq,hq'⟩ := count_mem.mp hd
  exact (h.bound _ hs _ hq hq' t ht htm).2

theorem CountFamily.degree_real (h : CountFamily m K L g c w)
    {s q : ℕ} (hs : s < L) (hq : 1 ≤ q) (hg : q ≤ g) :
    ((w s q).natDegree : ℝ) ≤ K + 1400 * √((m:ℝ)*K) * ScaleLog m K := by
  have hd := h.degree s hs q hq hg
  exact (show ((w s q).natDegree : ℝ) ≤ K + ((c s).natDegree : ℝ) by exact_mod_cast hd).trans
    (add_le_add_right (h.sel.deg s hs.le) _)

end ChebyshevSelector
