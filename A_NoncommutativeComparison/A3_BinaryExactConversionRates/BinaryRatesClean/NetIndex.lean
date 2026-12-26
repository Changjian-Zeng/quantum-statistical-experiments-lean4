import SandwichGrid
import JointAux

noncomputable section
namespace JointGrid
open Matrix QuantumCommon QCert BlockDiagMemory RegularBridge WindowBridge Filter
open scoped MatrixOrder ComplexOrder
set_option maxHeartbeats 2200000

abbrev Slots (k : ℕ) := Fin 2 × {s : ℝ // SignedNode (1/k) s}

def powerAt (k : ℕ) (l : Slots k) : ℝ := l.2.val

variable {I G : Type} [Fintype I] [DecidableEq I] [Fintype G] [DecidableEq G]
    {Z : Fin 2 → Sq I} {Y : Fin 2 → Sq G} {k : ℕ}

def factorAt (u : WordFixed.Charts Z) (k : ℕ) (l : Slots k) : Sq u.F :=
  CFC.sqrt (u.form l.1 (powerAt k l))

theorem slots_finite (hk : 2 ≤ k) : Finite (Slots k) := by
  have f := (rational_grid hk).1
  have b : {s : ℝ | SignedNode (1/k) s}.Finite := by
    apply (f.union (f.image (fun x => -x))).subset
    rintro s (h | h)
    · exact Or.inl h
    · exact Or.inr ⟨-s,h,neg_neg _⟩
  let _ := b.to_subtype
  infer_instance

theorem slots_open (hk : 2 ≤ k) : OpenPowers (powerAt k) := by
  rintro ⟨i,s,hs⟩
  change -1 < s ∧ s < 1 ∧ s ≠ 0
  rcases hs with h | h
  · obtain ⟨pos,top,_⟩ := (rational_grid hk).2 _ h
    exact ⟨by linarith,top,pos.ne'⟩
  · obtain ⟨pos,top,_⟩ := (rational_grid hk).2 _ h
    exact ⟨by linarith,by linarith,ne_of_lt (by linarith)⟩

theorem slots_positive (hk : 2 ≤ k) : ∃ l : Slots k, 0 < powerAt k l := by
  have kp : 1 < (k : ℝ) := by exact_mod_cast (by omega : 1 < k)
  have hp : 0 < 1/(k : ℝ) := one_div_pos.mpr (by linarith)
  have lt : 1/(k : ℝ) < 1 := (div_lt_one (by linarith : 0 < (k:ℝ))).mpr kp
  exact ⟨⟨0,1/k,Or.inl ⟨0,by simp,lt⟩⟩,hp⟩

theorem grid_of_aux (u : WordFixed.Charts Z) (v : WordFixed.Charts Y) {k₀ : ℕ}
    (aux : ∀ k, k₀ ≤ k → 2 ≤ k → ∀ t : ℝ, 0 < t →
      SingleAux (factorAt u k) (factorAt v k) (powerAt k) t) :
    WordFixed.GridSupply u v k₀ := by
  intro k hk ht η hη M _
  let _ := slots_finite ht
  have big := remove_aux (slots_open ht) (half_lt_self hη) (aux k hk ht _ (half_pos hη))
  obtain ⟨N,hn,Γ,all⟩ := ((eventually_ge_atTop M).and big).exists
  refine ⟨N,hn,Γ,?_⟩
  intro i s hs
  let l : Slots k := ⟨i,s,hs⟩
  apply point_grid.mp
  rw [show 4*η/4 = η by ring]
  exact (all l).plain (slots_open ht l).2.1

end JointGrid
#print axioms JointGrid.Slots
#print axioms JointGrid.powerAt
#print axioms JointGrid.factorAt
#print axioms JointGrid.slots_finite
#print axioms JointGrid.slots_open
#print axioms JointGrid.slots_positive
#print axioms JointGrid.grid_of_aux