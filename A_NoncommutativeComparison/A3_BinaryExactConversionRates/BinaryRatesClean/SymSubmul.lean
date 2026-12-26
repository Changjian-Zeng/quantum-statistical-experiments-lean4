import GroupAction

noncomputable section
namespace CongruentForms
open Matrix QuantumCommon QCert BlockDiagMemory JointGrid SingleSign
open scoped MatrixOrder ComplexOrder
set_option maxHeartbeats 1200000

variable {L : Type} [Fintype L] {c : L → ℝ} {g : Packet L → ℝ}

theorem sym_split {J : Type} [Fintype J] [DecidableEq J] {n : ℕ}
    (h : Ordinary c g) (X : Packet L) (t : ↥(typeSet J n)) :
    g (symPacket X n) ≤ ∏ j, g (symPacket X (t.val j)) := by
  let P := fun j => symPacket X (t.val j)
  exact (isometric_order h (symPacket X n) (piPacket P) (splitIso X.D t)
    (split_iso X.D t) (fun i => split_order (X.hp i) t)).trans_eq (pi_value h P)

theorem sym_submul (h : Ordinary c g) (X : Packet L) (m n : ℕ) :
    g (symPacket X (m+n)) ≤ g (symPacket X m) * g (symPacket X n) := by
  let a : Fin (m+n) → Fin 2 := Fin.addCases (fun _ => 0) (fun _ => 1)
  let t : ↥(typeSet (Fin 2) (m+n)) :=
    ⟨wordType a,Finset.mem_image.mpr ⟨a,Finset.mem_univ _,rfl⟩⟩
  have k (j : Fin 2) : t.val j = ∑ i, if a i = j then (1:ℕ) else 0 := by
    simp [t,wordType]
  have e : t.val 0 = m := by
    rw [k,Fin.sum_univ_add]
    simp [a,Fin.addCases_left,Fin.addCases_right]
  have f : t.val 1 = n := by
    rw [k,Fin.sum_univ_add]
    simp [a,Fin.addCases_left,Fin.addCases_right]
  simpa only [Fin.prod_univ_two,e,f] using sym_split h X t

theorem sym_zero (h : Ordinary c g) (X : Packet L) : g (symPacket X 0) = 1 := by
  let a : Fin 0 → X.D := Fin.elim0
  let t : ↥(typeSet X.D 0) :=
    ⟨wordType a,Finset.mem_image.mpr ⟨a,Finset.mem_univ _,rfl⟩⟩
  let _ : Unique ↥(typeSet X.D 0) :=
    { default := t
      uniq := fun u => Subtype.ext ((repr_type u).symm.trans
        (congrArg wordType (Subsingleton.elim (reprWord u) a))) }
  refine Eq.trans ?_ (ordinary_one h)
  let e := Equiv.ofUnique ↥(typeSet X.D 0) Unit
  refine ordinary_reindex h e fun i => ?_
  change (1:Sq Unit).submatrix e e = symAct (X.val i) 0
  rw [symAct_tensor,tensor_zero,Matrix.mul_one,sym_iso,submatrix_one_equiv]

end CongruentForms
#print axioms CongruentForms.sym_split
#print axioms CongruentForms.sym_submul
#print axioms CongruentForms.sym_zero