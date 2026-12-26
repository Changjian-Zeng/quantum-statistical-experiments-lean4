import RowKernels
import QuantumCommon.Laws

noncomputable section
namespace ListSpectrum
open QuantumCommon RowLists
set_option maxHeartbeats 1000000

structure Table (T : Type) where
  I : Type
  [fin : Fintype I]
  [dec : DecidableEq I]
  row : T → I → ℝ
  nonneg : ∀ t i, 0 ≤ row t i
  norm : ∀ t, ∑ i, row t i = 1

attribute [instance] Table.fin Table.dec
variable {T : Type}

def vac (T : Type) : Table T where
  I := Unit
  row := fun _ _ => 1
  nonneg := fun _ _ => zero_le_one
  norm := fun _ => by simp

def tensor (X Y : Table T) : Table T where
  I := X.I × Y.I
  row := fun t i => X.row t i.1 * Y.row t i.2
  nonneg := fun t i => mul_nonneg (X.nonneg _ _) (Y.nonneg _ _)
  norm t := by
    rw [Fintype.sum_prod_type,← Finset.sum_mul_sum,X.norm,Y.norm,one_mul]

def word (X : Table T) (n : ℕ) : Table T where
  I := Fin n → X.I
  row := fun t => law (X.row t) n
  nonneg := fun t => law_nonneg (X.row t) n (X.nonneg t)
  norm := fun t => law_sum (X.row t) n (X.norm t)

def weaker (X Y : Table T) : Prop := kernel Y.row X.row

theorem permute {X Y : Table T} (e : X.I ≃ Y.I)
    (h : ∀ t i, X.row t i = Y.row t (e i)) : weaker X Y := by
  refine ⟨fun i j => if e i = j then 1 else 0,fun i j => by dsimp; split <;> simp,?_,?_⟩
  · intro j
    simp [← Equiv.eq_symm_apply]
  intro t i
  simp [h]

theorem discard (X : Table T) : weaker (vac T) X := by
  refine ⟨fun _ _ => 1,fun _ _ => zero_le_one,fun i => ?_,fun t i => ?_⟩
  · change ∑ _ : Unit, (1:ℝ) = 1
    simp
  simp [vac,X.norm]

theorem reflexive (X : Table T) : weaker X X :=
  permute (Equiv.refl _) (fun _ _ => rfl)

theorem compose {X Y Z : Table T} (a : weaker X Y) (b : weaker Y Z) : weaker X Z := by
  obtain ⟨A,hA,nA,rA⟩ := a
  obtain ⟨B,hB,nB,rB⟩ := b
  refine ⟨fun i k => ∑ j, A i j * B j k,
    fun i k => Finset.sum_nonneg fun j _ => mul_nonneg (hA _ _) (hB _ _),?_,?_⟩
  · intro k
    rw [Finset.sum_comm]
    simp only [← Finset.sum_mul,nA,one_mul,nB]
  intro t i
  simp only [Finset.sum_mul,mul_assoc]
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum,rB,rA]

theorem product {X Y Z W : Table T} (a : weaker X Y) (b : weaker Z W) :
    weaker (tensor X Z) (tensor Y W) := by
  obtain ⟨A,hA,nA,rA⟩ := a
  obtain ⟨B,hB,nB,rB⟩ := b
  refine ⟨fun i j => A i.1 j.1 * B i.2 j.2,
    fun i j => mul_nonneg (hA _ _) (hB _ _),?_,?_⟩
  · intro j
    change ∑ i : X.I × Z.I, A i.1 j.1 * B i.2 j.2 = 1
    rw [Fintype.sum_prod_type]
    simp only [← Finset.mul_sum,nB,mul_one,nA]
  intro t i
  change ∑ j : Y.I × W.I, A i.1 j.1 * B i.2 j.2 * (Y.row t j.1 * W.row t j.2) =
    X.row t i.1 * Z.row t i.2
  rw [Fintype.sum_prod_type,← rA,← rB,Finset.sum_mul_sum]
  exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ =>
    mul_mul_mul_comm _ _ _ _

end ListSpectrum

#print axioms ListSpectrum.Table
#print axioms ListSpectrum.vac
#print axioms ListSpectrum.tensor
#print axioms ListSpectrum.word
#print axioms ListSpectrum.weaker
#print axioms ListSpectrum.permute
#print axioms ListSpectrum.discard
#print axioms ListSpectrum.reflexive
#print axioms ListSpectrum.compose
#print axioms ListSpectrum.product
