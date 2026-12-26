import SpliceClose

noncomputable section
namespace FlagSplice
open Real Matrix QuantumFlags FlagSlopes
open scoped ComplexOrder MatrixOrder
set_option maxHeartbeats 2000000

variable {I J O : Type} [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O]
  [Fintype J] [DecidableEq J]
  {X Y E F : Matrix I I ℂ} {U V B C : Matrix O O ℂ}


theorem central_return {p q : ℝ} (pr : Probe X Y E p q)
    (hx : X.PosSemidef) (hy : Y.PosSemidef) (tx : X.trace = 1) (ty : Y.trace = 1)
    (tu : U.trace = 1) (tv : V.trace = 1) (hv : V.PosSemidef) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ {n : ℕ} {D : Fin (n+1) → Fin (n+1) → Matrix I I ℂ}
      {A B : Fin (n+1) → Fin (n+1) → Matrix O O ℂ} {a b : Fin (n+1) → ℝ} {r : ℝ},
      (∀ j k, Piece X Y (D j k) (A j k) (B j k)) →
      (∀ j, 0 < a j) → (∀ j, 0 < b j) → 0 ≤ r →
      (∀ k, (r+r) • (1 : Matrix I I ℂ) ≤ 1 - ∑ j, D k j) →
      (∀ k, center V (incoming a A k) = a k • center V U) →
      (∀ k, center V (incoming b B k) = b k • center V V) →
      Accurate X Y a b D r ε → HasClassicalReturn X Y U V := by
  obtain ⟨ε,he,h⟩ := accuracy (O:=O) pr hx hy tx ty
  refine ⟨ε,he,?_⟩
  intro n D A B a b r P ha hb hr cap ea eb c
  apply linked_return P ha hb tx ty tu tv hv pr (d:=0) hr _ _ _ (h P ha hb c)
  · simpa using cap
  · intro k
    simp [increase,deficit,ea,eb,inv_smul_smul₀ (ha k).ne',inv_smul_smul₀ (hb k).ne']
  intro k
  simp [decrease,deficit,ea,eb,inv_smul_smul₀ (ha k).ne',inv_smul_smul₀ (hb k).ne']

end FlagSplice
