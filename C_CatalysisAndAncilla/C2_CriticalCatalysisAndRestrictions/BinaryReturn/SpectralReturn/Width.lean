import SpectralReturn.Law
import SpectralReturn.Fidelity

noncomputable section
namespace SpectralReturn
open Real Matrix BlockDiagMemory
set_option maxHeartbeats 1200000
variable {I : Type} [Fintype I] [DecidableEq I]

def outside (u v : Spec I) (b r : ℝ) :=
  ∑ i, ∑ j, if r < |posn u v i j - b| then wt u v i j else 0

theorem outside_zero (u v : Spec I) (r : ℝ) :
    outside u v 0 r = ∑ i, ∑ j, if r < |posn u v i j| then wt u v i j else 0 := by
  simp only [outside,sub_zero]

theorem mass_pos (u v : Spec I) (hu : IsQuantumState u.op) (hv : IsQuantumState v.op)
    (ho : 0 < (u.op * v.op).trace.re) : 0 < mass u v :=
  ho.trans_le ((rootFidelity_sq_ge_trace_mul hu.1 hv.1).trans (root_le u v hu hv))

theorem displacement {c M r b : ℝ} (hc : 0 < c) (hm : 0 < M) (u v : Spec I) (g : ℝ → ℝ)
    (hg : ∀ x, -M ≤ g x ∧ (|x| ≤ r → c ≤ g x))
    (he : eval u v (fun x => g (x-b)) ≤ 0) :
    c/(c+M) * mass u v ≤ outside u v b r := by
  rw [div_mul_eq_mul_div,div_le_iff₀ (add_pos hc hm),← sub_nonpos]
  refine le_trans ?_ he
  simp only [eval,mass,outside,Finset.mul_sum,Finset.sum_mul,← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
  split
  · have h := mul_le_mul_of_nonneg_left (hg (posn u v i j - b)).1 (wt_nn u v i j)
    linarith only [h]
  · rename_i h
    rw [zero_mul,sub_zero,mul_comm c]
    exact mul_le_mul_of_nonneg_left ((hg _).2 (le_of_not_gt h)) (wt_nn u v i j)

theorem geometry (u v : Spec I) {p r : ℝ} (hp : 0 < p) (hr : 0 ≤ r)
    (hm : 0 < mass u v) (h : ∀ b : ℝ, p * mass u v ≤ outside u v b r) :
    (∀ b : ℝ, p*r^2*mass u v ≤ ∑ i, ∑ j, wt u v i j * (posn u v i j - b)^2) ∧
      ∃ i j k l, 0 < wt u v i j ∧ 0 < wt u v k l ∧
        2*r < posn u v i j - posn u v k l := by
  constructor
  · intro b
    rw [mul_right_comm p]
    refine (mul_le_mul_of_nonneg_right (h b) (sq_nonneg r)).trans ?_
    simp only [outside,Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
    split
    · rename_i lt
      have sq := pow_le_pow_left₀ hr lt.le 2
      rw [sq_abs] at sq
      exact mul_le_mul_of_nonneg_left sq (wt_nn u v i j)
    rw [zero_mul]
    exact mul_nonneg (wt_nn u v i j) (sq_nonneg _)
  have far (b : ℝ) : ∃ i j, 0 < wt u v i j ∧ r < |posn u v i j - b| := by
    by_contra! bad
    refine ((mul_pos hp hm).trans_le (h b)).not_ge ?_
    refine Finset.sum_nonpos fun i _ => Finset.sum_nonpos fun j _ => ?_
    split
    · rename_i lt
      exact le_of_not_gt fun pos => lt.not_ge (bad i j pos)
    exact le_rfl
  let S := Finset.univ.filter (fun ij : I × I => 0 < wt u v ij.1 ij.2)
  have ne : S.Nonempty := by
    obtain ⟨i,j,hp',_⟩ := far 0
    exact ⟨(i,j),Finset.mem_filter.mpr ⟨Finset.mem_univ _,hp'⟩⟩
  obtain ⟨⟨k,l⟩,hk,low⟩ := S.exists_min_image (fun ij => posn u v ij.1 ij.2) ne
  obtain ⟨i,j,hi,hij⟩ := far (posn u v k l + r)
  have le : posn u v k l ≤ posn u v i j :=
    low (i,j) (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩)
  refine ⟨i,j,k,l,hi,(Finset.mem_filter.mp hk).2,?_⟩
  rcases lt_abs.mp hij with h'|h' <;> linarith

end SpectralReturn
