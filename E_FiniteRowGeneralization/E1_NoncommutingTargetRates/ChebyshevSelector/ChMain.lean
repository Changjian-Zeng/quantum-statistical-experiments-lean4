import ChKraus
import ChSelector
import ChRotate

namespace ChebyshevSelector
open Matrix Finset Polynomial BlockDiagMemory
variable {D J : Type} [Fintype D] [DecidableEq D] [Fintype J] [DecidableEq J]
    {P : Matrix J J ℂ} {m K : ℕ}

theorem selector_kraus (hK : 0 < K) (hm : 2*K ≤ m) (hD : Fintype.card D = m)
    (hp : P * P = P) (ha : Pᴴ = P) :
    ∃ c : ℕ → ℝ[X], Selector m K (K/3) c ∧ ∀ S : Finset D, S.card ≤ K/3 →
    ∃ Φ : CPMap (D → J) (D → J),
      Φ.krausSum = OccupQ P S * aeval (OccupCount D P) (SelectP m K * c S.card) ∧
      (∀ i, Φ.kraus i ∈ OccupSpan D P (S.card + (K+(c S.card).natDegree))) ∧
      (∀ i, (Φ.kraus i)ᴴ = Φ.kraus i) ∧
      (∀ i, OccupQ P S * Φ.kraus i = Φ.kraus i ∧ Φ.kraus i * OccupQ P S = Φ.kraus i) ∧
      (S.card < K/3 → ∃ h : 0 < Φ.krausLen,
        Φ.kraus ⟨0,h⟩ * RestMode P S = Occup P S ∧
        ∀ i, i.val ≠ 0 → Φ.kraus i * RestMode P S = 0) := by
  obtain ⟨c,hc⟩ := chebyshev_selector hK hm
  refine ⟨c,hc,fun S hs => ?_⟩
  obtain ⟨hpos,hdeg,hfirst⟩ := selector_effects hc hm hs
  obtain ⟨Φ,he,hl,hstar,hfix,hn,hzero,hrest⟩ :=
    positive_kraus hp ha S (SelectP m K * c S.card)
      (fun t ht => hpos t ht.1 (ht.2.trans_eq (congrArg Nat.cast hD)))
  refine ⟨Φ,he,fun i => occup_span_mono P (Nat.add_le_add_left hdeg _) (hl i),
    hstar,hfix,fun h => ⟨hn,?_,hrest⟩⟩
  simpa only [hfirst h (by omega),Real.sqrt_one,Complex.ofReal_one,one_smul] using hzero

end ChebyshevSelector
