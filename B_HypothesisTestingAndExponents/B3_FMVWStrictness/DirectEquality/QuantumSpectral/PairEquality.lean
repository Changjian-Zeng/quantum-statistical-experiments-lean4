import QuantumSpectral.PairCuts
import QuantumSpectral.PairWindow
import QuantumSpectral.Fusion
import QuantumSpectral.IID

noncomputable section
namespace QuantumSpectral
open Matrix Filter ZeroInterDuality
open scoped MatrixOrder ComplexOrder

variable {D : ℕ → ℕ} {I J : Type} [Fintype I] [Fintype J] [Nonempty I] [Nonempty J]
variable (X : (n : ℕ) → I → Mat (Fin (D n))) (Y : (n : ℕ) → J → Mat (Fin (D n)))

variable (hx : ∀ n i, (X n i).PosSemidef) (hy : ∀ n j, (Y n j).PosSemidef)
    (cx : ∀ n i j, X n i * X n j = X n j * X n i)
    (cy : ∀ n i j, Y n i * Y n j = Y n j * Y n i)

include hx hy cx cy in
theorem all_pairs (r : ℝ) :
    direct X Y false r = ⨅ i, ⨅ j, pairRate (fun n => X n i) (fun n => Y n j) false r := by
  refine le_antisymm (direct_pair_upper X Y false r) (cut_le fun d hd => ?_)
  have tests (i j) : Attains false d r (fun n => X n i) (fun n => Y n j) := by
    rw [← pair_lt]
    exact (hd.trans_le (iInf_le _ i)).trans_le (iInf_le _ j)
  obtain ⟨u,hu,v,hv,T,ht,w⟩ := pair_window X Y d r tests
  choose S hs step using fun n => fusion (X n) (Y n) (hx n) (hy n) (cx n) (cy n)
    (scale u n) (scale v n) (scale_pos _ _).le (scale_pos _ _).le (T n) (ht n)
  rw [direct_lt, rows_attain X Y false d r hx hy]
  refine ⟨S,hs,u,hu,v,hv,?_,?_⟩
  · exact w.mono fun n h => (le_add_of_nonneg_right (mul_nonneg (scale_pos v n).le
      (trace_pair (sum_psd _ (hy n)) (hs n).1))).trans ((step n).trans h)
  · exact w.mono fun n h => (le_add_of_nonneg_left (mul_nonneg (scale_pos u n).le
      (trace_pair (sum_psd _ (hx n)) (hs n).2))).trans ((step n).trans h)

include hx hy cx cy in
theorem pairs_coincide (r : ℝ)
    (eq : ∀ i j, pairRate (fun n => X n i) (fun n => Y n j) true r =
      pairRate (fun n => X n i) (fun n => Y n j) false r) (o : Bool) :
    direct X Y o r = ⨅ i, ⨅ j, pairRate (fun n => X n i) (fun n => Y n j) false r := by
  have all := all_pairs X Y hx hy cx cy r
  cases o
  · exact all
  · refine le_antisymm ?_ (all.ge.trans (direct_mono X Y r))
    apply le_trans (direct_pair_upper X Y true r)
    simp only [eq, le_refl]

omit [Fintype I] [Nonempty I] in
theorem iid_commute {m : ℕ} (A : I → Mat (Fin m))
    (comm : ∀ i j, A i * A j = A j * A i) (n : ℕ) (i j : I) :
    iid A n i * iid A n j = iid A n j * iid A n i := by
  unfold iid
  induction n with
  | zero => rfl
  | succ n ih =>
    exact (matTensor_mul (matTensorPow (A i) n) (matTensorPow (A j) n) (A i) (A j)).trans
      ((congrArg₂ matTensor ih (comm i j)).trans
        (matTensor_mul (matTensorPow (A j) n) (matTensorPow (A i) n) (A j) (A i)).symm)

end QuantumSpectral
