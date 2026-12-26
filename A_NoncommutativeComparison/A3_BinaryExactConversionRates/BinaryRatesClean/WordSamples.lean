import WordSource
import ChartPower
import MeshErrors
import SampledOrder
import MarkedMesh

noncomputable section
namespace WordFixed
open Matrix QuantumCommon QCert BlockDiagMemory RegularBridge Real ConsumerResolvent
open WindowBridge ConsumerColumn TernaryLift
open scoped MatrixOrder ComplexOrder
set_option maxHeartbeats 4500000

variable {I G : Type} [Fintype I] [DecidableEq I] [Fintype G] [DecidableEq G]
  {Z : Fin 2 → Sq I} {Y : Fin 2 → Sq G} {n : ℕ} {L h t d : ℝ}

def WordSamples (Z : Fin 2 → Sq I) (Y : Fin 2 → Sq G) (n : ℕ) (h t : ℝ) : Prop :=
  ∃ (w : Charts (compressed Z n)) (u : Charts (compressed Y n)) (Ψ : CPTPMap w.F u.F),
    ∀ i, Sample Ψ (w.form i) (u.form i) h t

theorem word_kraus (w : Charts (compressed Z n)) (u : Charts (compressed Y n))
    (Ψ : CPTPMap w.F u.F) :
    ∃ (E : Type) (_ : Fintype E) (_ : DecidableEq E) (_ : Nonempty E)
      (K : E → Matrix u.F w.F ℂ), Fintype.card E ≤
        (n+1)^(Fintype.card I ^ 2) * (n+1)^(Fintype.card G ^ 2) ∧
      (∑ e, (K e)ᴴ * K e) = 1 ∧ ∀ H : Sq u.F, meanDualApply Ψ H = ∑ e, (K e)ᴴ * H * K e := by
  cases isEmpty_or_nonempty w.F with
  | inl hem =>
    refine ⟨Unit,inferInstance,inferInstance,inferInstance,fun _ => 0,?_,?_,?_⟩
    · rw [Fintype.card_unit]
      exact Nat.one_le_iff_ne_zero.mpr (by positivity)
    · ext i
      exact isEmptyElim i
    · intro H
      ext i
      exact isEmptyElim i
  | inr hne =>
    obtain ⟨E,fe,de,ne,K,card,hn,dual⟩ := kraus_choice Ψ
    exact ⟨E,fe,de,ne,K,card.trans (Nat.mul_le_mul
      (w.size.trans (card_pairClass I n)) (u.size.trans (card_pairClass G n))),hn,dual⟩

def NearZero (Z : Fin 2 → Sq I) (L : ℝ) : Prop :=
  ∀ (n : ℕ) (w : Charts (compressed Z n)) (i : Fin 2)
    (U : Type) [Fintype U] (v : U → ℝ) (S : U → Sq (w.D i)),
    AtSpectrum (w.X i) v S → (∑ j, S j = 1) →
      RegularSource (effect (w.J i) S) (label v 0) n L

theorem sampled_row (hz : ∀ i, IsQuantumState (compressed Z n i))
    (hy : ∀ i, IsQuantumState (compressed Y n i))
    (w : Charts (compressed Z n)) (u : Charts (compressed Y n))
    {Ψ : CPTPMap w.F u.F} {E : Type} [Fintype E] {K : E → Matrix u.F w.F ℂ}
    (dual : ∀ H : Sq u.F, meanDualApply Ψ H = ∑ e, (K e)ᴴ * H * K e)
    (i : Fin 2) {C : ℝ}
    (sx : SpectralFloor (compressed Z n i) C) (sy : SpectralFloor (compressed Y n i) C)
    (lp : 0 ≤ L) (near : NearZero Z L) (hp : 0 < h) (small : h*L ≤ 1/5)
    (loss : n*(5*h*L^2) ≤ d) (cmp : Sample Ψ (w.form i) (u.form i) h t) :
    MeshRow (w.X i) (compressed Y n i) (w.J i) u.H K C t h d := by
  obtain ⟨M,fm,v,S,a,b,c⟩ := w.spectrum hz i sx
  obtain ⟨U,fu,y,Q,e,f,g⟩ := u.spectrum hy i sy
  refine ⟨u.D i,inferInstance,inferInstance,u.A i,u.X i,u.J i,u.iso i,u.restore hy i,
    u.factor i,u.state hy i,M,U,fm,fu,v,y,S,Q,a,e,b,f,c,g,?_,?_⟩
  · exact regular_control (effect_pos a (w.J i)) (effect_sum b (w.j_iso i))
      (fun j => (label_bound (t := 0) le_rfl c j).1) hp lp small loss (near n w i M v S a b)
  · exact sample_both dual (w.form_eq hz i a) (u.form_eq hy i e) cmp

end WordFixed
#print axioms WordFixed.WordSamples
#print axioms WordFixed.word_kraus
#print axioms WordFixed.NearZero
#print axioms WordFixed.sampled_row
