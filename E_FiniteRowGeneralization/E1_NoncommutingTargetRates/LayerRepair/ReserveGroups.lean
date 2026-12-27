import ReserveWords

/-! Add the available coefficient of a marked group by a three-term
identity. The only permutations here split whole groups. -/
noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory QCert
open scoped Kronecker

variable {ι I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  {Y B : ι → Sq I} {W T : ι → Sq J} {t n k : ℕ} {x y : ℝ}

theorem ReserveStep.group_power (p : ReserveStep Y B t n T) (k : ℕ) :
    ReserveStep Y B t ((k+1)*n) (fun i => tensorPowerMat (T i) (k+1)) := by
  have q : ReserveStep Y B t n (fun i => tensorPowerMat (T i) 1) := by
    refine (p.rearrange (singleSlot J)).congr fun i => ?_
    ext a b : 1
    simp only [submatrix_apply,tensorPowerMat_apply,Fin.prod_univ_one]
    rfl
  induction k with
  | zero => simpa only [zero_add,one_mul] using q
  | succ k ih =>
    rw [Nat.succ_mul]
    refine ((ih.kron q).rearrange (splitWord J (k+1) 1)).congr fun i => ?_
    rw [tensor_split (T i) (k+1) 1]

namespace ReserveEmission

def group (Y B : ι → Sq I) (t : ℕ) (W T : ι → Sq J) (k : ℕ) (x : ℝ) : Prop :=
  ReserveEmission Y B t (k*(t+1)+t) (fun i =>
    tensorPowerMat (W i) (k+1) - (1-x) • tensorPowerMat (T i) (k+1))

theorem first (p : ReserveEmission Y B t t (fun i => W i - (1-x) • T i)) :
    group Y B t W T 0 x := by
  unfold group
  simp only [Nat.zero_mul,Nat.zero_add]
  change ReserveEmission Y B t t (fun i =>
    tensorPowerMat (W i) 1 - (1-x) • tensorPowerMat (T i) 1)
  refine (p.rearrange (singleSlot J)).congr fun i => ?_
  ext a b : 1
  simp only [submatrix_apply,Matrix.sub_apply,Matrix.smul_apply,tensorPowerMat_apply,
    Fin.prod_univ_one]
  rfl

theorem next (u : ReserveStep Y B t (t+1) T)
    (d : ReserveStep Y B t (t+1) (fun i => W i - T i))
    (p : group Y B t W T k x) (z : group Y B t W T k 0)
    (q : group Y B t W T 0 y) : group Y B t W T (k+1) (x+y) := by
  unfold group at *
  simp only [zero_mul,zero_add,sub_zero,one_smul] at z q
  have l := u.group_power 0 p
  have v : ReserveStep Y B t (t+1) (fun i =>
      tensorPowerMat (W i) 1 - tensorPowerMat (T i) 1) := by
    refine (d.rearrange (singleSlot J)).congr fun i => ?_
    ext a b : 1
    simp only [submatrix_apply,Matrix.sub_apply,tensorPowerMat_apply,Fin.prod_univ_one]
    rfl
  have m := v z
  have r := (u.group_power k).prepend q
  rw [zero_add,one_mul] at l
  rw [Nat.add_comm t ((k+1)*(t+1))] at r
  rw [Nat.succ_mul,show k*(t+1)+(t+1)+t = k*(t+1)+t+(t+1) by omega] at r ⊢
  refine (((l.add m).add r).rearrange (splitWord J (k+1) 1)).congr fun i => ?_
  rw [RowEmission.split_coefficient,tensor_split (W i) (k+1) 1,
    tensor_split (T i) (k+1) 1]
  rfl

theorem groups (u : ReserveStep Y B t (t+1) T)
    (d : ReserveStep Y B t (t+1) (fun i => W i - T i))
    (p : group Y B t W T 0 x) (z : group Y B t W T 0 0) (k : ℕ) :
    group Y B t W T k (((k:ℝ)+1)*x) ∧ group Y B t W T k 0 := by
  induction k with
  | zero => simpa using And.intro p z
  | succ k ih =>
    rw [Nat.cast_succ,show (((k:ℝ)+1)+1)*x = ((k:ℝ)+1)*x+x by ring]
    exact ⟨next u d ih.1 ih.2 p,by simpa only [add_zero] using next u d ih.2 ih.2 z⟩

end ReserveEmission
end QuantumCommon
