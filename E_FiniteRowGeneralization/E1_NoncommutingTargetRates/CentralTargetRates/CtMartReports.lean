import CtMartTranslate

namespace CentralTargetRates
open Matrix QCert Finset QuantumCommon
open scoped Classical
variable {T D J : Type} [Fintype D] [DecidableEq D] [Fintype T] [DecidableEq T]
    [Fintype J] [DecidableEq J] {m k : ℕ} {Y : T → Sq J} {B : D → Sq J} {σ : Sq J}
    {γ ε p : ℝ} {z π : T → D → ℝ} {ρ : T → D → Sq J} {V : T → Sq J}
local notation "U" => Fin k → D
local notation "W" => Fin m → D
local notation "Tag" => Unit ⊕ T
local notation "H" => Unit ⊕ Fin k

theorem correct_reports (h : SlotPrep Y B σ γ ε p z π ρ V) (hp : 0 < p) (hp' : p ≤ 1)
    (A : Tag → Set D) (ha : A (.inl ()) = ∅) (ha' : ∀ i a, a ∈ A (.inr i) ↔ B a * Y i ≠ 0)
    (S : Tag → W → Fin (k+1) ↪o Fin m) (hS : ∀ t, IsPick (A t) (S t))
    (R : W → Fin k ↪o Fin m) (w : T → Tag → ℝ)
    (hw : ∀ i t, 0 ≤ w i t) (hw' : ∀ i, ∑ t, w i t = 1)
    (hA : ∀ i j, w i (.inr j) ≠ 0 → A (.inr j) ⊆ A (.inr i))
    {e ξ : ℝ} (he : 0 ≤ e) (he' : ∀ i, 1-e ≤ w i (.inr i)) (hx : 0 ≤ ξ) (hx' : ξ ≤ 1)
    (hf : 2^m * ε^(m-k) ≤ ξ)
    (hc : 8*(4*(1+(m.choose k:ℝ)+m.choose (k+1))*e + 32*ξ/p^k) ≤ 1/((k:ℝ)+1))
    (r : Tag → T → U → ℝ) (hr : ∀ t i u, 0 ≤ r t i u)
    (ho : ∀ t i u, (∃ j, B (u j) * Y i = 0) → r t i u = 0)
    (ht : ∀ t i u, |r t i u - TailMass (z i) (A t) R u| ≤ 8*ξ)
    (hn : ∀ P : Tag → U → H → ℝ, (∀ t v a, 0 ≤ P t v a) → (∀ t v, ∑ a, P t v a = 1) →
      ∀ i, ∑ u, ∑ t, w i t * (r t i u +
        (1-ξ)*SlotMass (PickMass (z i) (A t) (S t)) (P t) u) = 1) :
    ∃ P : Tag → U → H → ℝ, (∀ t v a, 0 ≤ P t v a) ∧ (∀ t v, ∑ a, P t v a = 1) ∧
      ∀ i u, ∑ t, w i t * (r t i u +
        (1-ξ)*SlotMass (PickMass (z i) (A t) (S t)) (P t) u) = law (π i) k u := by
  let C (i : T) := A (.inr i)
  let G (i : T) := S (.inr i)
  let f (i t : T) := w i (.inr t) * (1-ξ)
  let L (i : T) (u : U) := ∑ t, w i t * r t i u
  let Q (i : T) (u : U) := L i u + ∑ t, SlotMass (Picked z C G f i t) (fun v => FlatSlot v) u
  have hQ (i : T) : ∑ u, Q i u = 1 := by
    let P (_ : Tag) (v : U) := FlatSlot v
    have hm := hn P (fun _ _ _ => by dsimp [P]; positivity) (fun _ v => flat_total v) i
    refine Eq.trans (sum_congr rfl fun u _ => ?_) hm
    have hh := (report_form (z i) A ha S w r ξ P i u).symm
    dsimp only [P,Q,L,C,G,f] at hh ⊢
    exact hh
  obtain ⟨hb,hc'⟩ := report_margin hp hp' he hx hc
  have hd (i : T) : 1 - ReportBound m k p e ξ ≤ f i i * (∑ v : W,
      if MainWord (C i) k v then law (z i) m v else 0) ∧ f i i ≤ 1 :=
    report_diag (hw i (.inr i)) ((single_le_sum (fun t _ => hw i t) (mem_univ _)).trans
      (hw' i).le) (he' i) hx hx' ((prep_failure h i _ (ha' i)).trans hf) hb
  have hη : 0 ≤ ReportBound m k p e ξ := (show 0 ≤ e + 2*ξ by positivity).trans hb
  have haC (i t : T) (hf' : f i t ≠ 0) : C t ⊆ C i :=
    hA i t (fun hz => hf' (by simp [f,hz]))
  obtain ⟨P,hP,hP',_,hword⟩ := correct_picks z π C G (fun t => hS (.inr t)) f
    (fun i t => mul_nonneg (hw i _) (sub_nonneg.mpr hx')) haC
    (fun i a => (h.mass i a).le) h.total h.nonneg h.sum
    (fun i => (prep_condition h i _ (ha' i)).1) (fun i => (prep_condition h i _ (ha' i)).2.1)
    (fun i => report_shrink _ (hw i) (hw' i) i (he' i) hx) hc' hη hc hd Q L (fun _ _ => rfl)
    (report_tail_bound h hp A ha' R w hw hw' he he' hx hf r hr ho ht) hQ
  let F := Sum.elim (fun _ : Unit => fun v : U => FlatSlot v) P
  refine ⟨F,?_,?_,?_⟩
  · rintro (_ | i) v a
    · dsimp [F]
      positivity
    · exact hP i v a
  · rintro (_ | i) v
    · exact flat_total v
    · exact hP' i v
  · intro i u
    have hh := report_form (z i) A ha S w r ξ F i u
    have ht' := hword i u
    dsimp only [F,L,C,G,f,Sum.elim_inr] at hh ht' ⊢
    exact hh.trans ht'

end CentralTargetRates
