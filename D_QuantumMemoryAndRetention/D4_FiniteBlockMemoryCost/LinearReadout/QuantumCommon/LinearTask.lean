import QuantumCommon.LinearMany
import QuantumCommon.TaskRecord
import QuantumCommon.DecisionOutput
import QuantumCommon.TriangleLabels

noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped ComplexOrder MatrixOrder Kronecker
variable {k d a r : ℕ} {c : ℂ}

variable {F : Type} {δ : ℝ}

variable {T G : Type} [Fintype F] [Fintype G] [DecidableEq F] [DecidableEq G]
    {P Q : Matrix F F ℂ} {S R : Matrix G G ℂ} {Z : T → Type} [∀ t, Fintype (Z t)]
    [∀ t, Nonempty (Z t)] {X Y : (t : T) → Z t → ℝ}

set_option maxHeartbeats 1200000 in
theorem linear_task (hd : 0 < d)
    (mix : ∀ {P Q : Matrix (Fin d) (Fin d) ℂ}, P.PosSemidef → Q.PosSemidef →
      ∃ K : Fin d → Fin d → Matrix (Fin 2) (Fin d) ℂ, ∃ w, linearReadout P Q K w)
    (hp : IsQuantumState P) (hq : IsQuantumState Q)
    (hs : IsQuantumState S) (hr : IsQuantumState R)
    (E : Fin 3 → Matrix G G ℂ) (he : ∀ r, (E r).PosSemidef) (hsum : ∑ r, E r = 1)
    (h₁ : testRow E S 1 = 0) (h₀ : testRow E R 0 = 0)
    (hf : testRow E S 2 ∈ Set.Icc 0 (1 / (12424 * (d:ℝ))))
    (hg : testRow E R 2 ∈ Set.Icc 0 (1 / (12424 * (d:ℝ))))
    (ho : taskRecord P Q d X Y) :
    taskRecord (P ⊗ₖ S) (Q ⊗ₖ R) 2 X Y := by
  obtain ⟨J,inst,B,hB,hM⟩ := ho
  let U j := B j * P * (B j)ᴴ
  let W j := B j * Q * (B j)ᴴ
  obtain ⟨hU,tU⟩ := triangle_state B hB P hp
  obtain ⟨hW,tW⟩ := triangle_state B hB Q hq
  choose K w hk using fun j => mix (hU j) (hW j)
  obtain ⟨A,hA,hdec⟩ := triangle_labels K w (fun j => (hk j).1)
  let C := fun t : J × pairSlot d => A t.1 t.2 * B t.1
  have hC : ∑ t, (C t)ᴴ * C t = 1 := triangle_compose B A hB hA
  obtain ⟨D,hD,hout⟩ := decision_output C hC E he hsum
  refine ⟨_,_,D,hD,?_⟩
  intro t
  obtain ⟨M,hm,hm',hx,hy⟩ := hM t
  obtain ⟨V,hv,k,hn,hu,hx',hy'⟩ := linear_many hd hU hW tU tW hk hf hg M hm hm'
  obtain ⟨N,hN,hN',hread⟩ := hdec (Z t) (Z t ⊕ Fin 2) V
    (fun i j => k i (.inr j)) hv (fun i j => hn i (.inr j)) (fun j => hu (.inr j))
  obtain ⟨L,hL,hL',hfinal⟩ := hout (Z t) N (fun i j => k i (.inl j)) hN hN'
    (fun i j => hn i (.inl j)) (fun j => hu (.inl j))
  have halign (H : Matrix F F ℂ) (i : Z t) :
      (∑ l, testRow (N l) (C l * H * (C l)ᴴ) i) =
        ∑ l, k i (.inr l) * riskLabel (fun j =>
          bornLaw (B j * H * (B j)ᴴ) (K j) (w j) (V j)) l := by
    simpa only [C,conjTranspose_mul,Matrix.mul_assoc] using
      hread (fun j => B j * H * (B j)ᴴ) i
  refine ⟨L,hL,hL',?_,?_⟩
  · rw [← hx]
    funext i
    unfold recordLaw
    rw [hfinal P S hp hs,halign]
    exact (success_apply hs hsum (k i) (riskLabel (fun j =>
      bornLaw (U j) (K j) (w j) (V j))) 0 (.inl ⟨rfl,h₁⟩)).trans (hx' i)
  · rw [← hy]
    funext i
    unfold recordLaw
    rw [hfinal Q R hq hr,halign]
    exact (success_apply hr hsum (k i) (riskLabel (fun j =>
      bornLaw (W j) (K j) (w j) (V j))) 1 (.inr ⟨rfl,h₀⟩)).trans (hy' i)

end QuantumCommon
