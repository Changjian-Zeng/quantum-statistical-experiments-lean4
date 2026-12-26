import ClusterData
import DoubleCluster
import AllSamples
noncomputable section
namespace SpectralPairs
open Matrix Filter Topology
open scoped ComplexOrder MatrixOrder

variable {m : ℕ} {A B : Mat m} {X : Mat 3} {b : Fin 3 → ℝ}

theorem matrix_cluster (p : Support A B X b) (σ : Equiv.Perm (Fin 3))
    (eq : b (σ 0) = b (σ 1)) :
    ∃ a c d e g : ℝ, DoubleCluster (b (σ 0)) (b (σ 2)) a c d e g
      (fun j => atoms p j (σ 0)) (fun j => atoms p j (σ 1)) (fun j => atoms p j (σ 2)) := by
  let Z := (normalized X b).submatrix σ σ
  refine ⟨(Z 0 0).re + (Z 1 1).re, (Z 2 2).re, (corner Z 0 1).re,
    (corner Z 1 2).re + (corner Z 2 0).re, Z.det.re,
    p.positive _,p.positive _, normalized_pos p (σ 2),
    (Complex.pos_iff.mp (corner_pos p (σ.injective.ne (show (0:Fin 3) ≠ 1 by decide)))).1,
    ?_,fun j => atoms_pos p j _,fun j => atoms_pos p j _,fun j => atoms_pos p j _,
    ?_,?_,fun j => (ternary_data p σ j).2.2⟩
  · exact ((mul_pos (mul_pos (atoms_pos p 0 _) (atoms_pos p 0 _)) (atoms_pos p 0 _))).trans_eq
      (ternary_data p σ 0).2.2
  · intro j
    have h := (ternary_data p σ j).1
    simp only [← eq] at h
    unfold Z
    linear_combination h
  · intro j
    have h := (ternary_data p σ j).2.1
    simp only [← eq] at h
    unfold Z
    linear_combination h

theorem ordered_weight (p : Support A B X b) (j : ℕ) {i l : Fin 3} (e : i ≤ l) :
    b (rankIndex 3 l)^j * atoms p j (rankIndex 3 l) ≤
      b (rankIndex 3 i)^j * atoms p j (rankIndex 3 i) := by
  have a (k) : b k ^ j * atoms p j k = rootsAt p j k :=
    mul_div_cancel₀ _ (pow_ne_zero _ (p.positive _).ne')
  rw [a,a]
  exact roots_rank p j e

theorem cluster_moment (p : Support A B X b) (σ : Equiv.Perm (Fin 3)) {r : ℝ}
    (hr : 0 < r) (lr : r < 1)
    (h : Branch (Real.sqrt r) (fun j => atoms p j (σ 0)) ∧
      Branch (Real.sqrt r) (fun j => atoms p j (σ 1)) ∧
      Branch (Real.sqrt r) (fun j => atoms p j (σ 2))) : MomentGerm p := by
  refine full_moment p (Real.sqrt_pos.2 hr)
    ((Real.sqrt_lt' (by norm_num : (0:ℝ)<1)).mpr (by simpa using lr)) ?_
  intro i
  obtain ⟨k,rfl⟩ := σ.surjective i
  fin_cases k
  · exact h.1
  · exact h.2.1
  · exact h.2.2

theorem double_high (p : Support A B X b)
    (e : b (rankIndex 3 0) = b (rankIndex 3 1)) (l : b (rankIndex 3 2) < b (rankIndex 3 0)) :
    MomentGerm p := by
  let σ := rankIndex 3
  obtain ⟨a,c,d,f,g,h⟩ := matrix_cluster p σ e
  have hr := div_pos h.pw h.pv
  have lr := (div_lt_one h.pv).mpr l
  apply cluster_moment p σ hr lr
  apply cluster_branches hr lr h.pd h.pg
  apply upper_cluster h
  intro j
  have u := ordered_weight p j (show (0 : Fin 3) ≤ 1 by decide)
  have v := ordered_weight p j (show (1 : Fin 3) ≤ 2 by decide)
  rw [← e] at u v
  exact ⟨le_of_mul_le_mul_left u (pow_pos h.pv j),v⟩

theorem double_low (p : Support A B X b)
    (e : b (rankIndex 3 2) = b (rankIndex 3 1)) (l : b (rankIndex 3 2) < b (rankIndex 3 0)) :
    MomentGerm p := by
  let σ := (Equiv.swap (0 : Fin 3) 2).trans (rankIndex 3)
  have s : σ 0 = rankIndex 3 2 := by simp [σ]
  have u : σ 1 = rankIndex 3 1 := by simp [σ,Equiv.swap_apply_def]
  have v : σ 2 = rankIndex 3 0 := by simp [σ]
  have eq : b (σ 0) = b (σ 1) := by rw [s,u,e]
  obtain ⟨a,c,d,f,g,h⟩ := matrix_cluster p σ eq
  have hr := div_pos h.pv h.pw
  have lr : b (σ 0) / b (σ 2) < 1 := (div_lt_one h.pw).mpr (by rwa [s,v])
  apply cluster_moment p σ hr lr
  have K := lower_cluster h (by
    intro j
    rw [s,u,v]
    have m := ordered_weight p j (show (1 : Fin 3) ≤ 2 by decide)
    have n := ordered_weight p j (show (0 : Fin 3) ≤ 1 by decide)
    rw [← e] at m n
    exact ⟨le_of_mul_le_mul_left m (pow_pos (p.positive _) j),n⟩)
  have D := cluster_branches hr lr (div_pos h.pb h.pg) (inv_pos.mpr h.pg) K
  exact ⟨reciprocal_branch D.1,reciprocal_branch D.2.1,reciprocal_branch D.2.2⟩

theorem repeated_germ (p : Support A B X b)
    (l : b (rankIndex 3 2) < b (rankIndex 3 0))
    (e : b (rankIndex 3 0) = b (rankIndex 3 1) ∨ b (rankIndex 3 1) = b (rankIndex 3 2)) :
    MomentGerm p := by
  rcases e with e|e
  · exact double_high p e l
  · exact double_low p e.symm l

end SpectralPairs