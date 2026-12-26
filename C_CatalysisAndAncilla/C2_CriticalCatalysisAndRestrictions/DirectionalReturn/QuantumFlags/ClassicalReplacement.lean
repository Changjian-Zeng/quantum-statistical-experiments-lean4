import QuantumFlags.PeakLabels
import QuantumFlags.TaggedKraus

noncomputable section
namespace QuantumFlags
open Matrix
open scoped ComplexOrder MatrixOrder Kronecker
variable {I O J R : Type*} [Fintype I] [DecidableEq I] [Fintype O]
  [Fintype J] [DecidableEq J] [Fintype R]

/-- A positive classical register, returned independently in each row,
using one and the same family of operators. -/
def ClassicalReplacement (J R : Type*) [DecidableEq J] [Fintype R]
    (X Y : Matrix I I ℂ) (U V : Matrix O O ℂ) : Prop :=
  ∃ (S : Finset J) (a b : S → ℝ) (K : (S × S × R) → Matrix (S × O) (I × S) ℂ),
    (∀ j, 0 < a j) ∧ (∀ j, 0 < b j) ∧ ∑ j, a j = 1 ∧ ∑ j, b j = 1 ∧
    (∑ z, (K z)ᴴ * K z = 1) ∧
    (∑ z, K z * (X ⊗ₖ labelState a) * (K z)ᴴ) = labelState a ⊗ₖ U ∧
    (∑ z, K z * (Y ⊗ₖ labelState b) * (K z)ᴴ) = labelState b ⊗ₖ V

theorem replace_support (a b : J → ℝ) (d : J → ℂ)
    (X Y : Matrix I I ℂ) (U V : Matrix O O ℂ)
    (M N : J → J → R → Matrix O I ℂ)
    (l : FlagRow a X U M) (s : FlagRow b Y V N) (h : OverlapData a b d M N) :
    ClassicalReplacement J R X Y U V := by
  obtain ⟨S,ne,act,closed,same⟩ := peak_labels a b d X Y U V M N l s h
  have pa := fun j hj => (act j hj).1
  have pb := fun j hj => (act j hj).2
  obtain ⟨tp, left⟩ := restricted_row a X U M l S pa
    (fun j hj k hk r => (closed j hj k hk r).1)
  obtain ⟨_, right⟩ := restricted_row b Y V N s S pb
    (fun j hj k hk r => (closed j hj k hk r).2)
  let A := fun (j k : S) r => M j k r
  obtain ⟨p,hp,mp,lp⟩ := normalize_row a S ne pa
    (fun j k => ∑ r, A j k r * X * (A j k r)ᴴ) U left
  obtain ⟨q,hq,mq,rq⟩ := normalize_row b S ne pb
    (fun j k => ∑ r, A j k r * Y * (A j k r)ᴴ) V (by
      intro k
      rw [← right k]
      refine Finset.sum_congr rfl fun j _ => congrArg (fun T => b j • T) ?_
      exact Finset.sum_congr rfl fun r _ => same j j.property k k.property r)
  exact ⟨S, p, q, taggedKraus A, hp, hq, mp, mq, tagged_tp A tp,
    tagged_action A X p U lp, tagged_action A Y q V rq⟩

omit [Fintype J] in
theorem exclude_exact :
    ¬ ClassicalReplacement J R sourceLeft sourceRight (target P) (target Q) := by
  rintro ⟨S, a, b, K, ha, hb, ma, _, tp, result⟩
  exact no_exact_channel a b ha hb ma K tp result

end QuantumFlags
