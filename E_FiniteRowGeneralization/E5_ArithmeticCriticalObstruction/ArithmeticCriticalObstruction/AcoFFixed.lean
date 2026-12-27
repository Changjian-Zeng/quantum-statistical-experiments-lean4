import AcoFLocal

namespace ArithmeticCriticalObstruction
open Matrix Finset QuantumCommon BlockDiagMemory QCert
open scoped MatrixOrder ComplexOrder Kronecker

open Filter Topology CatalystCenterPetz

variable {ι I J : Type} [Fintype ι] [Nonempty ι] [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J] {α : Type} {l : Filter α}

theorem f_fixed [Nonempty I] {X : ι → Sq I} {Z : α → ι → Sq I}
    (hx : ∀ i, IsFaithfulState (X i)) (hi : Function.Injective X)
    (hz : ∀ᶠ x in l, ∀ i, IsQuantumState (Z x i))
    (hc : ∀ i, Tendsto (fun x => Z x i) l (𝓝 (X i))) :
    ∃ c : ℕ, ∀ k : ℕ, ∀ᶠ x in l, plainBlocks X (Z x) (k+c) k := by
  classical
  obtain ⟨r⟩ := ‹Nonempty ι›
  have hs := fun i => (hx i).isQuantumState
  obtain ⟨d,hd,T,⟨p,_,ht⟩,e⟩ := shifted_preparation hs hi hx (hs r)
  obtain ⟨q,_,hq⟩ := faithful_preparation hs noisy_letter_faithful
    (fun i j h => congrArg _ (hi h))
  let c := max p q
  have ht' := prepared_pad hs ht (le_max_left p q)
  have hq' := prepared_pad hs hq (le_max_right p q)
  refine ⟨c,fun k => ?_⟩
  let A := fun i => tensorPowerMat (X i) k ⊗ₖ tensorPowerMat (X i) c
  have hw (i : ι) : IsQuantumState (A i) := by
    have u := tensorPowerMat_isQuantumState (hs i) k
    have v := tensorPowerMat_isQuantumState (hs i) c
    refine ⟨u.1.kronecker v.1,?_⟩
    unfold A
    rw [trace_kronecker,u.2,v.2,one_mul]
  have hl : Exact A noisyLetter := exact_trans
    (mean_drop_left _ _ (fun i => (tensorPowerMat_isQuantumState (hs i) k).2)) hq'
  obtain ⟨a,ha,D,hD,h⟩ := interior_words
    (fun i => tensorPowerMat_isQuantumState (hs i) c) hs (hs r) hd ht' e k
  have hb := f_recover (Z := fun x i => tensorPowerMat (Z x i) k) ha
    (tensorPowerMat_posDef (hx r).1 k) hw hD hl h
    (hz.mono (fun _ hh i => tensorPowerMat_isQuantumState (hh i) k)) (f_word_near hc k)
  filter_upwards [hb] with x hx'
  obtain ⟨Φ,hΦ⟩ := (common_relabel_iff (splitWord I k c) (Equiv.refl _)
    A (fun i => tensorPowerMat (Z x i) k)).mp hx'
  refine ⟨Φ,fun i => ?_⟩
  dsimp only
  rw [tensor_split]
  exact hΦ i

end ArithmeticCriticalObstruction
