import ChCountMain

namespace ChebyshevSelector
open Polynomial Real Finset

variable {D : Type} [DecidableEq D] [Fintype D] {m K g : ℕ} {b r : ℝ}

structure CountSelector (D : Type) [DecidableEq D] [Fintype D] (m K g : ℕ) (b r : ℝ) where
  d : ℕ
  cap : (d:ℝ) ≤ 1400 * √((m:ℝ)*K) * ScaleLog m K
  c : ℕ → ℝ[X]
  sel : Selector m K (K/3) c
  main : CountMain D m K (K/3) d c
  tests : CountSystem D m K (K/3) g d c b r

theorem count_selector (hK : 0 < K) (hm : 2*K ≤ m) (hg : K/3+g ≤ K)
    (hD : Fintype.card D = m) (hb : b ≤ K) (hr : r ≤ 1) :
    Nonempty (CountSelector D m K g b r) := by
  obtain ⟨c,h⟩ := chebyshev_selector hK hm
  let d := ⌊1400 * √((m:ℝ)*K) * ScaleLog m K⌋₊
  have hd (s : ℕ) (hs : s ≤ K/3) : (c s).natDegree ≤ d := Nat.le_floor (h.deg s hs)
  obtain ⟨M⟩ := count_main h hm (by omega) hD hd
  obtain ⟨T⟩ := count_system h hK hm hg hD hb hr (fun s hs => hd s hs.le)
  have hs := zero_le_one.trans (scale_log hK (by omega : K ≤ m))
  exact ⟨d,Nat.floor_le (by positivity),c,h,M,T⟩

theorem CountSelector.balance (h : CountSelector D m K g b r) (U : Finset D)
    {V : Type*} [AddCommGroup V] [Module ℝ V] (A : Finset D × Finset D → V) (E : V) :
    ((∑ s ∈ range (K/3+1), ∑ S : CountBlock D s, ∑ i, (h.main.col S.val i U)^2 • E) +
      ∑ x ∈ countPairs univ (K/3) g, if x.2 ⊆ U then
        ∑ i, (h.main.col x.1 i U)^2 • A x else 0) +
      (m.choose K : ℝ)⁻¹ •
        (∑ J : CountBlock D K, ∑ i, ∑ j, ((h.tests.cols J).col i j U)^2 •
          CountEffect (countPairs J.val (K/3) g) b (exp (-r * K / 8)) E A i) = E := by
  rw [h.main.sum U E,h.main.extra U A g]
  exact h.tests.balance U A E

end ChebyshevSelector
