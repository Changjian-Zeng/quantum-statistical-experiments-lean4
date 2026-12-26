import QuantumSpectral.Product
import QuantumSpectral.Recurrence
import QuantumSpectral.Repeat
import QuantumSpectral.PairEquality

noncomputable section
namespace QuantumSpectral
open Matrix Filter ZeroInterDuality
open scoped MatrixOrder ComplexOrder

def unitBlock : Blocks (1 : Mat (Fin 1)) where
  size := 1
  wt := fun _ => 1
  proj := fun _ => 1
  nn := fun _ => zero_le_one
  hp := fun _ => by simp [Proj]
  orth := fun i j h => (h (Subsingleton.elim i j)).elim
  eq := by simp [synth]

variable {m : ℕ} {A B : Mat (Fin m)}

def powers (E : Blocks A) : (n : ℕ) → Blocks (matTensorPow A n)
  | 0 => unitBlock
  | n+1 => prodBlocks (powers E n) E

theorem total_powers (E : Blocks A) (F : Blocks B) (n : ℕ) (u v : ℝ) :
    total (powers E n) (powers F n) u v = mass (leftMass E F) (rightMass E F) n u v := by
  induction n generalizing u v with
  | zero =>
    change total unitBlock unitBlock u v = min u v
    rw [total, Fintype.sum_prod_type]
    change (∑ i : Fin 1, ∑ j : Fin 1, min (u * leftMass unitBlock unitBlock (i,j))
      (v * rightMass unitBlock unitBlock (i,j))) = min u v
    rw [Fin.sum_univ_one, Fin.sum_univ_one]
    simp [unitBlock,leftMass,rightMass,weight]
  | succ n ih =>
    exact (total_product (powers E n) (powers F n) E F u v).trans
      (by rw [mass]; exact Finset.sum_congr rfl fun _ _ => ih _ _)

theorem equal_pair (ha : A.PosSemidef) (hb : B.PosSemidef) (r : ℝ) :
    pairRate (matTensorPow A) (matTensorPow B) true r =
      pairRate (matTensorPow A) (matTensorPow B) false r := by
  obtain ⟨a,P,nn,hp,op,e⟩ := positive_pieces ha
  obtain ⟨b,Q,mm,hq,oq,f⟩ := positive_pieces hb
  let E : Blocks A := ⟨m,a,P,nn,hp,op,e⟩
  let F : Blocks B := ⟨m,b,Q,mm,hq,oq,f⟩
  refine le_antisymm (cut_le fun d h => ?_) (direct_mono _ _ r)
  rw [pair_lt, spectral_iff true d r (iid_positive ha) (iid_positive hb) (powers E) (powers F)] at h
  rw [pair_lt, spectral_iff false d r (iid_positive ha) (iid_positive hb) (powers E) (powers F)]
  obtain ⟨u,hu,v,hv,k⟩ := h
  refine ⟨u,hu,v,hv,?_⟩
  let c := curve (leftMass E F) (rightMass E F) u v
  obtain ⟨one, nnc, mul, zero⟩ := curve_spec (leftMass E F) (rightMass E F)
    (fun i => mul_nonneg (nn _) (weight_nn E F i))
    (fun i => mul_nonneg (mm _) (weight_nn E F i)) u v
  have often : ∃ᶠ n in atTop, c n ≤ 1 := by
    apply Filter.Frequently.mono k
    intro n h
    rwa [total_powers] at h
  have all := repeat_bound c one nnc mul zero often
  exact Filter.Eventually.of_forall (fun n => by rw [total_powers]; exact all n)

end QuantumSpectral
