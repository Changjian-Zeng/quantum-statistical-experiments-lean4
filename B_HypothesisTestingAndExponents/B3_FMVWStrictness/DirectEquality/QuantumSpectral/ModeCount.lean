import QuantumSpectral.WordTags
import Mathlib.Data.Fintype.Perm

noncomputable section
namespace QuantumSpectral
open Finset
variable {ι : Type} [Fintype ι] [DecidableEq ι] {n : ℕ}

theorem tag_total (w : Fin n → ι) : ∑ i, (tagOf w i).val = n := by
  simpa [tagOf] using (card_eq_sum_card_fiberwise (s := univ) (t := univ) (f := w)
    (fun _ _ => mem_univ _)).symm

theorem mode_witness {q : ι → Fin (n+1)} (h : 0 < multiplicity n q) :
    ∃ w : Fin n → ι, tagOf w = q := by
  obtain ⟨w, hw⟩ := card_pos.mp h
  exact ⟨w, (mem_filter.mp hw).2⟩

omit [Fintype ι] in
private theorem tag_card (w : Fin n → ι) (i : ι) :
    Fintype.card {j // w j = i} = (tagOf w i).val :=
  Fintype.card_subtype _

/-- A relabeling of positions decomposes into independent bijections on each letter. -/
private def positionEquiv (v w : Fin n → ι) :
    {e : Equiv.Perm (Fin n) // w ∘ e = v} ≃
      (∀ i : ι, {j // v j = i} ≃ {j // w j = i}) where
  toFun e i := e.val.subtypeEquiv (fun j => by rw [← congrFun e.property j]; rfl)
  invFun f := ⟨Equiv.ofFiberEquiv f, funext (Equiv.ofFiberEquiv_map f)⟩
  left_inv e := by
    apply Subtype.ext
    apply Equiv.ext
    intro j
    rfl
  right_inv f := by
    funext i
    apply Equiv.ext
    rintro ⟨j, rfl⟩
    rfl

omit [Fintype ι] in
private theorem tag_perm (w : Fin n → ι) (e : Equiv.Perm (Fin n)) :
    tagOf (w ∘ e) = tagOf w := by
  funext i
  apply Fin.ext
  rw [← tag_card, ← tag_card]
  exact Fintype.card_congr (positionEquiv _ w ⟨e, rfl⟩ i)

private theorem position_count (v w : Fin n → ι) (hv : tagOf v = tagOf w) :
    (univ.filter fun e : Equiv.Perm (Fin n) => w ∘ e = v).card =
      ∏ i, (tagOf w i).val.factorial := by
  rw [← Fintype.card_subtype, Fintype.card_congr (positionEquiv v w), Fintype.card_pi]
  refine prod_congr rfl fun i _ => ?_
  have he : Fintype.card {j // v j = i} = Fintype.card {j // w j = i} := by
    rw [tag_card, tag_card, hv]
  rw [Fintype.card_equiv (Fintype.equivOfCardEq he), tag_card, hv]

theorem mode_factorial (q : ι → Fin (n+1)) (h : 0 < multiplicity n q) :
    multiplicity n q * (∏ i, (q i).val.factorial) = n.factorial := by
  obtain ⟨w, rfl⟩ := mode_witness h
  let s := univ.filter fun v : Fin n → ι => tagOf v = tagOf w
  have maps : Set.MapsTo (fun e : Equiv.Perm (Fin n) => w ∘ e)
      (↑(univ : Finset (Equiv.Perm (Fin n)))) (↑s) :=
    fun e _ => mem_filter.mpr ⟨mem_univ _, tag_perm w e⟩
  calc
    _ = ∑ _v ∈ s, ∏ i, (tagOf w i).val.factorial := by
        rw [sum_const, smul_eq_mul]; rfl
    _ = ∑ v ∈ s, (univ.filter fun e : Equiv.Perm (Fin n) => w ∘ e = v).card :=
      sum_congr rfl fun v hv => (position_count v w (mem_filter.mp hv).2).symm
    _ = n.factorial := by
      rw [← card_eq_sum_card_fiberwise maps, card_univ, Fintype.card_perm, Fintype.card_fin]

end QuantumSpectral
