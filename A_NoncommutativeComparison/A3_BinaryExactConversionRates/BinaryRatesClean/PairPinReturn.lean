import BinaryPinSupply
import QuantumCommon.BinRepeat

noncomputable section
namespace PinnedRates.Faithful
open JointGrid (Packet)
open Matrix QuantumCommon BlockDiagMemory QCert
open scoped MatrixOrder ComplexOrder Kronecker NNReal
set_option maxHeartbeats 1900000

theorem returned_normal {x y t : Space} (nt : t ≠ 0) (h : Rel (x * t) (y * t)) :
    ∃ C : Packet (Fin 2), (∀ i, IsQuantumState (C.val i)) ∧ Rel (x * tag C) (y * tag C) := by
  have a := mass_pos 0 nt
  have b := mass_pos 1 nt
  let u := label _ _ (inv_pos.mpr a) (inv_pos.mpr b)
  have n : N (t*u) := by
    intro i
    rw [map_mul]
    fin_cases i
    · change mass 0 t * mass 0 u = _
      unfold u
      rw [label_zero,mul_inv_cancel₀ a.ne']
    · change mass 1 t * mass 1 u = _
      unfold u
      rw [label_one,mul_inv_cancel₀ b.ne']
  have g := rel_mul h u
  rw [mul_assoc,mul_assoc y] at g
  obtain ⟨C,eq⟩ := tag_surj (t*u)
  rw [← eq] at g n
  exact ⟨C,(normal_tag C).mp n,g⟩

variable {X Y : Packet (Fin 2)}

theorem returned_block (hx : N (tag X)) (ne : tag X ≠ 1)
    {n m : ℕ} {t : Space} (nt : t ≠ 0)
    (h : Rel (tag X ^ n * t) (tag Y ^ m * t)) :
    ∃ (C : Packet (Fin 2)) (k : ℕ), (∀ i, IsQuantumState (C.val i)) ∧
      Exact (fcBlock X.val k) C.val ∧ fixedBlocks X.val Y.val C.val n m := by
  obtain ⟨C,hc,u⟩ := returned_normal nt h
  obtain ⟨k,f⟩ := pair_supply hx ne ((normal_tag C).mpr hc)
  rw [pair_pow] at f
  rw [pair_pow,pair_pow] at u
  have w : Exact ((X.tensor n).prod C).val ((Y.tensor m).prod C).val := u
  exact ⟨C,k,hc,rel_tag.mp f,w⟩

theorem returned_rate (hx : N (tag X)) (hy : N (tag Y)) (ne : tag X ≠ 1)
    (joint : ∀ m : ℕ, 0 < m →
      ∃ z : Space, z ≠ 0 ∧ Rel (tag X ^ (m+1) * z) (tag Y ^ m * z)) :
    FcAtLeastOne X.val Y.val := by
  intro r hr lt
  obtain ⟨m,hm⟩ := exists_nat_gt (r / (1-r))
  have d := sub_pos.mpr lt
  have hp : 0 < m := by
    have : (0:ℝ) < m := lt_of_le_of_lt (div_nonneg hr d.le) hm
    exact_mod_cast this
  obtain ⟨z,nt,h⟩ := joint m hp
  obtain ⟨C,k,hc,f,w⟩ := returned_block hx ne nt h
  apply binRepeat_eventual (fun i => ((normal_tag X).mp hx i).2)
    (fun i => ((normal_tag Y).mp hy i).2) (fun i => (hc i).2) f w (Nat.succ_pos m) hr
  rw [lt_div_iff₀ (by positivity),Nat.cast_succ]
  linarith only [(div_lt_iff₀ d).mp hm]

end PinnedRates.Faithful
#print axioms PinnedRates.Faithful.returned_normal
#print axioms PinnedRates.Faithful.returned_block
#print axioms PinnedRates.Faithful.returned_rate