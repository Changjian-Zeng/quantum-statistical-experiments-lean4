import AffineOrbit
import QuantumCommon.Join
import QuantumCommon.Discard
noncomputable section
namespace LieMemory
open Matrix Module QuantumCommon BlockDiagMemory
open scoped MatrixOrder ComplexOrder Kronecker
variable {h d a n m k e t : ℕ} {X : Fin h → Space d}

abbrev Word (d n : ℕ) := Fin n → Fin d
abbrev copies (X : Fin h → Space d) (n : ℕ) (i : Fin h) := tensorPowerMat (X i) n

def Admissible (A : Fin h → Space a) :=
  (∀ i, IsQuantumState (A i)) ∧
    ((∃ v, v ≠ 0 ∧ ∀ i, v ∈ LinearMap.range (A i).mulVecLin) ∨
     (h = 2 ∧ ∀ i j, i ≠ j → A i * A j ≠ 0))

def Feasible (aux : Bool) (X : Fin h → Space d) (n m k : ℕ) :=
  0 < k ∧ (RankExact k (copies X n) (copies X m) ∨
    (aux = true ∧ ∃ a, ∃ A : Fin h → Space a, Admissible A ∧
      RankExact k (fun i => copies X n i ⊗ₖ A i) (fun i => copies X m i ⊗ₖ A i)))

def cost (aux : Bool) (X : Fin h → Space d) (n m : ℕ) :=
  sInf {k | Feasible aux X n m k}

theorem drop (hx : ∀ i, IsFaithfulState (X i)) (le : m ≤ n) :
    Exact (copies X n) (copies X m) := by
  obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le le
  obtain ⟨Φ,hΦ⟩ := exact_drop (fun i => tensorPowerMat (X i) m)
    (fun i => tensorPowerMat (X i) l) (fun i => by rw [tensorPowerMat_trace,(hx i).2,one_pow])
  refine ⟨relabel (splitWord (Fin d) m l) (Equiv.refl _) Φ, fun i => ?_⟩
  dsimp only [copies] at hΦ ⊢
  rw [tensor_split, relabel_apply,hΦ i]
  rfl

theorem optimal (aux : Bool) (hx : ∀ i, IsFaithfulState (X i)) (le : m ≤ n) :
    Feasible aux X n m (cost aux X n m) := by
  obtain ⟨Φ,hΦ⟩ := drop hx le
  refine Nat.sInf_mem (s := {k | Feasible aux X n m k}) ?_
  exact ⟨Fintype.card (Word d m) + 1, Nat.succ_pos _, Or.inl
    ⟨Φ,fun j => (rank_le_card_height _).trans (Nat.le_succ _),hΦ⟩⟩

theorem cost_le {aux : Bool} (h : Feasible aux X n m k) : cost aux X n m ≤ k :=
  Nat.sInf_le h

structure OrderedBlocks (X : Fin h → Space d) (m e t : ℕ) where
  count : ℕ
  block : Fin count → Matrix (Word d m) (Word d m) ℂ
  resolution : ∑ j, block j = 1
  adjoint : ∀ j, (block j)ᴴ = block j
  idem : ∀ j, block j * block j = block j
  invariant : ∀ i j, block j * copies X m i = copies X m i * block j
  indexed : ∀ j, ∃ (U : Matrix (Word d m) (Fin e → Fin (t*(m+1))) ℂ)
    (V : Matrix (Fin e → Fin (t*(m+1))) (Word d m) ℂ), block j = U * V

theorem OrderedBlocks.width (B : OrderedBlocks X m e t) (j : Fin B.count) :
    (B.block j).rank ≤ t^e * (m+1)^e := by
  obtain ⟨U,V,hv⟩ := B.indexed j
  rw [hv, ← mul_pow]
  exact (rank_mul_le_left U V).trans ((rank_le_card_width U).trans_eq (by simp))

def OrderedBlocks.channel (B : OrderedBlocks X m e t) : CPTPMap (Word d m) (Word d m) where
  krausLen := B.count
  kraus := B.block
  trace_preserving := by simp only [B.adjoint, B.idem, B.resolution]

theorem OrderedBlocks.fixed (B : OrderedBlocks X m e t) (i : Fin h) :
    B.channel.apply (copies X m i) = copies X m i := by
  change ∑ j, B.block j * copies X m i * (B.block j)ᴴ = _
  simp only [B.adjoint, B.invariant, Matrix.mul_assoc, B.idem,
    ← Matrix.mul_sum, B.resolution, Matrix.mul_one]

theorem ordered_upper (aux : Bool) (hx : ∀ i, IsFaithfulState (X i)) (le : m ≤ n)
    (ht : 0 < t) (B : OrderedBlocks X m e t) :
    cost aux X n m ≤ t^e * (m+1)^e := by
  obtain ⟨Φ,hΦ⟩ := drop hx le
  apply cost_le
  refine ⟨by positivity, Or.inl ⟨B.channel.comp Φ, fun j => ?_, fun i => ?_⟩⟩
  · exact (rank_mul_le_left _ _).trans (B.width (finProdFinEquiv.symm j).1)
  · rw [CPTPMap.comp_apply, hΦ, B.fixed]

end LieMemory
