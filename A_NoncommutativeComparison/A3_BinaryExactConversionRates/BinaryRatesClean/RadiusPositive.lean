import SymRadius
import SymSubmul

noncomputable section
namespace CongruentForms
open Matrix QuantumCommon QCert BlockDiagMemory JointGrid SingleSign Real
open scoped MatrixOrder ComplexOrder
set_option maxHeartbeats 1200000

variable {L : Type} [Fintype L] {c : L → ℝ} {g : Packet L → ℝ}

theorem sym_unit (h : Ordinary c g) (n : ℕ) : g (symPacket (Packet.one L) n) = 1 := by
  let a : Fin n → Unit := fun _ => ()
  let t : ↥(typeSet Unit n) :=
    ⟨wordType a,Finset.mem_image.mpr ⟨a,Finset.mem_univ _,rfl⟩⟩
  let _ : Unique ↥(typeSet Unit n) :=
    { default := t
      uniq := fun u => Subtype.ext ((repr_type u).symm.trans
        (congrArg wordType (Subsingleton.elim (reprWord u) a))) }
  refine Eq.trans ?_ (ordinary_one h)
  let e := Equiv.ofUnique ↥(typeSet Unit n) Unit
  refine ordinary_reindex h e fun i => ?_
  change (1:Sq Unit).submatrix e e = symAct (1:Sq Unit) n
  rw [symAct_one,submatrix_one_equiv]

theorem radius_unit (h : Ordinary c g) : symRadius c g (Packet.one L) = 1 := by
  have m := sym_maximum h (Packet.one L)
  apply le_antisymm
  · apply (rpow_le_rpow_iff m.1.1 zero_le_one h.degree).mp
    simpa only [one_rpow,pow_one,sym_unit h] using m.1.2 1 one_pos
  refine m.2 ⟨zero_le_one,fun n _ => ?_⟩
  rw [one_rpow,one_pow,sym_unit h]

theorem radius_from_frame (h : Ordinary c g) (X : Packet L)
    (V : Matrix X.D Unit ℂ) (hv : Vᴴ * V = 1) {z : ℝ} (hz : 0 < z)
    (le : ∀ i, V * (z • (1:Sq Unit)) * Vᴴ ≤ X.val i) :
    z ≤ symRadius c g X := by
  refine (sym_maximum h X).2 ⟨hz.le,fun n _ => ?_⟩
  let P := symPacket (Packet.one L) n
  have e : (z^(∑ i,c i))^n =
      g (packetOf (fun i => z^n • P.val i) (fun i => (P.hp i).smul (pow_pos hz n))) := by
    rw [scale_uniform h P (pow_pos hz n),← rpow_natCast_mul hz.le,
      mul_comm (n:ℝ) (∑ i,c i),rpow_mul_natCast hz.le,sym_unit h,mul_one]
  rw [e]
  have iden : (symAct V n)ᴴ * symAct V n = 1 := by
    rw [symAct_star,symAct_mul,hv,symAct_one]
  refine isometric_order h _ _ (symAct V n) iden (fun i => ?_)
  have cmp : V * (z • (1:Sq Unit)) * Vᴴ ≤ (1:ℝ) • X.val i := by
    rw [one_smul]
    exact le i
  have p := symAct_order (Matrix.PosDef.one.smul hz) cmp n
  rw [symAct_smul,one_pow,one_smul] at p
  exact p

theorem radius_pos (h : Ordinary c g) (X : Packet L) [Nonempty X.D] :
    0 < symRadius c g X := by
  let a := Classical.arbitrary X.D
  let V : Matrix X.D Unit ℂ := Matrix.of fun i _ => if i = a then 1 else 0
  have hv : Vᴴ * V = 1 := by
    ext i j : 1
    simp [V,Matrix.mul_apply,conjTranspose_apply,Subsingleton.elim i j]
  obtain ⟨z,hz,le⟩ := frame_margin X V (u := log 2) (log_pos (by norm_num))
  refine hz.trans_le (radius_from_frame h X V hv hz fun i => ?_)
  simpa only [exp_log (by norm_num : (0:ℝ) < 2),show (2:ℝ) - 1 = 1 by norm_num,
    one_smul] using le i

end CongruentForms
#print axioms CongruentForms.sym_unit
#print axioms CongruentForms.radius_unit
#print axioms CongruentForms.radius_from_frame
#print axioms CongruentForms.radius_pos