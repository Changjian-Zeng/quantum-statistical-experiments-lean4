import FcbLDistrib

namespace FixedCatalystBridge
open Matrix Finset QuantumCommon BlockDiagMemory QCert CriticalBlockStructure CatalyticStructure
open scoped MatrixOrder ComplexOrder Kronecker

variable {T I D H : Type} [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D]
  [Fintype H] [DecidableEq H] {X : T → Sq I} {Y : T → Sq D} {K : T → Sq H}
  {a b n m : ℕ}

abbrev Branch (I D : Type) {a : ℕ} (b : ℕ) (j : Fin a) :=
  (Fin j.val → I) × (Fin (reserve b j) → D)

abbrev AuxSpace (I D : Type) (a b : ℕ) := Σ j : Fin a, Branch I D b j

def directFamily (X : T → Sq I) (Y : T → Sq D) (a b : ℕ) (i : T)
    (c : ℂ := ((1 / (a : ℝ) : ℝ) : ℂ)) : Sq (AuxSpace I D a b) :=
  c • fiberSum (D := fun j : Fin a => Branch I D b j)
    (fun j => tensorPowerMat (X i) j.val ⊗ₖ tensorPowerMat (Y i) (reserve b j))

theorem direct_distrib (X : T → Sq I) (Y : T → Sq D) (K : T → Sq H) (a b : ℕ) (i : T) :
    directFamily X Y a b i ⊗ₖ K i =
      (cyclicRow X Y K a b ((1 / (a : ℝ) : ℝ) : ℂ) i).submatrix
        (Equiv.sigmaProdDistrib (fun j : Fin a => Branch I D b j) H)
        (Equiv.sigmaProdDistrib (fun j : Fin a => Branch I D b j) H) :=
  fiber_distrib (D := fun j : Fin a => Branch I D b j)
    (fun j => tensorPowerMat (X i) j.val ⊗ₖ tensorPowerMat (Y i) (reserve b j)) (K i) _

theorem direct_pair (X : T → Sq I) (Y : T → Sq D) (K : T → Sq H) (a b : ℕ) :
    Exact (fun i => directFamily X Y a b i ⊗ₖ K i)
      (cyclicRow X Y K a b ((1 / (a : ℝ) : ℝ) : ℂ)) ∧
    Exact (cyclicRow X Y K a b ((1 / (a : ℝ) : ℝ) : ℂ))
      (fun i => directFamily X Y a b i ⊗ₖ K i) :=
  relabel_pair (Equiv.sigmaProdDistrib (fun j : Fin a => Branch I D b j) H)
    _ _ (direct_distrib X Y K a b)

theorem fixed_catalyst_state (hx : ∀ i, IsQuantumState (X i)) (hy : ∀ i, IsQuantumState (Y i))
    (ha : 0 < a) (b : ℕ) (i : T) : IsQuantumState (directFamily X Y a b i) :=
  fiber_state (D := fun j : Fin a => Branch I D b j) (A := fun j =>
    tensorPowerMat (X i) j.val ⊗ₖ tensorPowerMat (Y i) (reserve b j)) ha
    (fun j => product_state (power_state (hx i) j.val) (power_state (hy i) (reserve b j)))

theorem fixed_catalyst_common_support
    (hx : ∀ i j, LinearMap.range (X i).mulVecLin = LinearMap.range (X j).mulVecLin)
    (hy : ∀ i j, LinearMap.range (Y i).mulVecLin = LinearMap.range (Y j).mulVecLin)
    (a b : ℕ) (i j : T) :
    LinearMap.range (directFamily X Y a b i).mulVecLin =
      LinearMap.range (directFamily X Y a b j).mulVecLin := by
  have h (r : Fin a) := product_same_range (power_range hx r.val)
    (power_range hy (reserve b r)) i j
  unfold directFamily
  exact le_antisymm (fiber_range_le _ (fun r => (h r).le)) (fiber_range_le _ (fun r => (h r).ge))

theorem direct_trivial (X : T → Sq I) (Y : T → Sq D) (a b : ℕ) :
    Exact (cyclicRow X Y (fun i => tensorPowerMat (X i) 0) a b ((1 / (a : ℝ) : ℝ) : ℂ))
      (fun i => directFamily X Y a b i) ∧
    Exact (fun i => directFamily X Y a b i)
      (cyclicRow X Y (fun i => tensorPowerMat (X i) 0) a b ((1 / (a : ℝ) : ℝ) : ℂ)) := by
  have h : (fun i => tensorPowerMat (X i) 0) = (fun _ => (1 : Sq (Fin 0 → I))) := by
    funext i
    ext x y : 1
    rw [tensorPowerMat_apply, Matrix.one_apply, ite_eq_left (Subsingleton.elim _ _)]
    simp
  rw [h]
  have eq := direct_pair X Y (fun _ => (1 : Sq (Fin 0 → I))) a b
  have u := strip_trivial (J := Fin 0 → I) (fun i => directFamily X Y a b i)
  exact ⟨exact_trans eq.2 u.1, exact_trans u.2 eq.1⟩

theorem fixed_catalyst_prepared (hx : ∀ i, IsQuantumState (X i)) (hy : ∀ i, IsQuantumState (Y i))
    (ha : 0 < a) (_hb : 0 < b) (h : plainBlocks X Y a b) :
    Exact (fun i => tensorPowerMat (X i) (2*a - 1)) (fun i => directFamily X Y a b i) := by
  let E := fun i => tensorPowerMat (X i) 0
  have f := cycle_prepare (fun i => (hx i).2) (fun i => (hy i).2)
    ha (attach_idle E h) 0 (exact_id E)
  exact change_length (d := 0+2*a-1) (by omega) (exact_trans f (direct_trivial X Y a b).1)

theorem fixed_catalyst_forward (hx : ∀ i, IsQuantumState (X i)) (hy : ∀ i, IsQuantumState (Y i))
    (ha : 0 < a) (_hb : 0 < b) (h : plainBlocks X Y a b)
    (n m : ℕ) (hl : a*m ≤ b*n) :
    fixedBlocks X Y (fun i => directFamily X Y a b i) n m :=
  twin_fixed (direct_trivial X Y a b) (cycle_forward (fun i => (hx i).2) (fun i => (hy i).2) ha
    (attach_idle (fun i => tensorPowerMat (X i) 0) h) _ n m hl)

theorem fixed_catalyst_reverse (hx : ∀ i, IsQuantumState (X i)) (hy : ∀ i, IsQuantumState (Y i))
    (ha : 0 < a) (_hb : 0 < b) (h : plainBlocks Y X b a)
    (n m : ℕ) (hl : b*n ≤ a*m) :
    fixedBlocks Y X (fun i => directFamily X Y a b i) m n :=
  twin_fixed (direct_trivial X Y a b) (cycle_reverse (fun i => (hx i).2) (fun i => (hy i).2) ha
    (attach_idle (fun i => tensorPowerMat (X i) 0) h) _ n m hl)

end FixedCatalystBridge
