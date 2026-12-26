import SpectralDomain

noncomputable section
namespace RowCompare
open QuantumCommon RowLists ListSpectrum
open scoped Classical ENNReal
set_option maxHeartbeats 2200000
variable {T : Type} {X : Table T}

/-- A finite table with unrestricted strictly positive total masses. -/
structure ArrayTable (X : Table T) where
  I : Type
  [finite : Fintype I]
  [dec : DecidableEq I]
  row : T → I → ℝ
  nn : ∀ i a, 0 ≤ row i a
  equal : ∀ i j, X.row i = X.row j → row i = row j
  inc : ∀ i j, contains (X.row i) (X.row j) → contains (row i) (row j)
  common : ∃ a, ∀ i, row i a ≠ 0

attribute [instance] ArrayTable.finite ArrayTable.dec

def embed (Z : Table T) (h : Z ∈ domain X) : ArrayTable X where
  I := Z.I
  row := Z.row
  nn := Z.nonneg
  equal := h.1.1
  inc := h.1.2
  common := h.2

def atom (X : Table T) : ArrayTable X where
  I := Unit
  row _ _ := 1
  nn _ _ := zero_le_one
  equal _ _ _ := rfl
  inc _ _ _ _ _ := one_ne_zero
  common := ⟨(),fun _ => one_ne_zero⟩

def stack (A B : ArrayTable X) : ArrayTable X where
  I := A.I ⊕ B.I
  row i := Sum.elim (A.row i) (B.row i)
  nn i a := by cases a with
    | inl a => exact A.nn i a
    | inr b => exact B.nn i b
  equal i j h := by rw [A.equal i j h,B.equal i j h]
  inc i j h a := by cases a with
    | inl a => exact A.inc i j h a
    | inr b => exact B.inc i j h b
  common := by
    obtain ⟨a,h⟩ := A.common
    exact ⟨.inl a,h⟩

def join (A B : ArrayTable X) : ArrayTable X where
  I := A.I × B.I
  row i a := A.row i a.1 * B.row i a.2
  nn i a := mul_nonneg (A.nn i a.1) (B.nn i a.2)
  equal i j h := by rw [A.equal i j h,B.equal i j h]
  inc i j h a ha := mul_ne_zero (A.inc i j h a.1 (left_ne_zero_of_mul ha))
    (B.inc i j h a.2 (right_ne_zero_of_mul ha))
  common := by
    obtain ⟨a,h⟩ := A.common
    obtain ⟨b,k⟩ := B.common
    exact ⟨(a,b),fun i => mul_ne_zero (h i) (k i)⟩

def mass (A : ArrayTable X) (i : T) : ℝ := ∑ a, A.row i a

theorem mass_pos (A : ArrayTable X) (i : T) : 0 < mass A i := by
  obtain ⟨a,h⟩ := A.common
  exact Finset.sum_pos' (fun b _ => A.nn i b)
    ⟨a,Finset.mem_univ a,lt_of_le_of_ne (A.nn i a) (h i).symm⟩

def normal (A : ArrayTable X) : Table T where
  I := A.I
  row i a := A.row i a / mass A i
  nonneg i a := div_nonneg (A.nn i a) (mass_pos _ _).le
  norm i := by rw [← Finset.sum_div]; exact div_self (mass_pos A i).ne'

theorem normal_domain (A : ArrayTable X) : normal A ∈ domain X := by
  obtain ⟨a,ha⟩ := A.common
  refine ⟨⟨?_,?_⟩,a,fun i => div_ne_zero (ha i) (mass_pos _ _).ne'⟩
  · intro i j h
    simp [normal,mass,A.equal i j h]
  intro i j h b hb
  exact div_ne_zero (A.inc i j h b (fun h => hb (by change A.row i b / mass A i = 0; rw [h,zero_div]))) (mass_pos A j).ne'

end RowCompare

#print axioms RowCompare.ArrayTable
#print axioms RowCompare.embed
#print axioms RowCompare.atom
#print axioms RowCompare.stack
#print axioms RowCompare.join
#print axioms RowCompare.mass
#print axioms RowCompare.mass_pos
#print axioms RowCompare.normal
#print axioms RowCompare.normal_domain
