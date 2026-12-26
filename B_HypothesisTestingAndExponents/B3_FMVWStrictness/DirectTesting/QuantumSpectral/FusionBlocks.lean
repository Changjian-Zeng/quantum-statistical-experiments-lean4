import QuantumSpectral.Weighted

/-! Combining pairwise tests for two families with separate common projections. -/
namespace QuantumSpectral
open Matrix

variable {I J : Type} [Fintype I] [Fintype J]

private theorem min_sum (a : ℝ) (b : J → ℝ) (ha : 0 ≤ a) (hb : ∀ j, 0 ≤ b j) :
    min a (∑ j, b j) ≤ ∑ j, min a (b j) := by
  by_cases hit : ∃ j, a ≤ b j
  · obtain ⟨j,hj⟩ := hit
    have pos (k : J) (_ : k ∈ Finset.univ) : 0 ≤ min a (b k) := le_min ha (hb k)
    have h := Finset.single_le_sum pos (Finset.mem_univ j)
    rw [min_eq_left hj] at h
    exact (min_le_left _ _).trans h
  · push Not at hit
    exact (min_le_right _ _).trans_eq (Finset.sum_congr rfl
      fun j _ => (min_eq_right (hit j).le).symm)

theorem min_sum_sum (a : I → ℝ) (b : J → ℝ) (ha : ∀ i, 0 ≤ a i) (hb : ∀ j, 0 ≤ b j) :
    min (∑ i, a i) (∑ j, b j) ≤ ∑ i, ∑ j, min (a i) (b j) := by
  rw [min_comm]
  refine (min_sum _ a (Finset.sum_nonneg fun j _ => hb j) ha).trans ?_
  refine Finset.sum_le_sum fun i _ => ?_
  rw [min_comm]
  exact min_sum _ b (ha i) hb

theorem collect_mass {K : Type} [Fintype K] (a : I → K → ℝ) (b : J → K → ℝ)
    (ha : ∀ i k, 0 ≤ a i k) (hb : ∀ j k, 0 ≤ b j k) :
    (∑ k, min (∑ i, a i k) (∑ j, b j k)) ≤ ∑ i, ∑ j, ∑ k, min (a i k) (b j k) := by
  calc
    _ ≤ ∑ k, ∑ i, ∑ j, min (a i k) (b j k) := Finset.sum_le_sum fun k _ =>
      min_sum_sum _ _ (fun i => ha i k) (fun j => hb j k)
    _ = _ := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)

variable {N m n : ℕ}

private theorem merged (X : I → Mat (Fin N)) (a : I → Fin m → ℝ) (P : Fin m → Mat (Fin N))
    (eq : ∀ i, X i = synth (a i) P) :
    (∑ i, X i) = synth (fun k => ∑ i, a i k) P := by
  simp only [eq, synth, Complex.ofReal_sum, Finset.sum_smul]
  rw [Finset.sum_comm]

theorem fusion_blocks (X : I → Mat (Fin N)) (Y : J → Mat (Fin N))
    (a : I → Fin m → ℝ) (b : J → Fin n → ℝ)
    (P : Fin m → Mat (Fin N)) (Q : Fin n → Mat (Fin N))
    (ha : ∀ i t, 0 ≤ a i t) (hp : ∀ t, Proj (P t))
    (op : ∀ t u, t ≠ u → P t * P u = 0) (eqx : ∀ i, X i = synth (a i) P)
    (hb : ∀ j t, 0 ≤ b j t) (hq : ∀ t, Proj (Q t))
    (oq : ∀ t u, t ≠ u → Q t * Q u = 0) (eqy : ∀ j, Y j = synth (b j) Q)
    (u v : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (T : I → J → Mat (Fin N)) (ht : ∀ i j, Eff (T i j)) :
    ∃ S : Mat (Fin N), Eff S ∧
      u * ((∑ i, X i) * (1-S)).trace.re + v * ((∑ j, Y j) * S).trace.re ≤
        8 * ∑ i, ∑ j, (u * (X i*(1-T i j)).trace.re + v * (Y j*T i j).trace.re) := by
  let E (i : I) : Blocks (X i) := ⟨m, a i, P, ha i, hp, op, eqx i⟩
  let F (j : J) : Blocks (Y j) := ⟨n, b j, Q, hb j, hq, oq, eqy j⟩
  let U : Blocks (∑ i, X i) :=
    ⟨m, fun t => ∑ i, a i t, P, fun t => Finset.sum_nonneg fun i _ => ha i t,
      hp, op, merged X a P eqx⟩
  let V : Blocks (∑ j, Y j) :=
    ⟨n, fun t => ∑ j, b j t, Q, fun t => Finset.sum_nonneg fun j _ => hb j t,
      hq, oq, merged Y b Q eqy⟩
  have sub : total U V u v ≤ ∑ i, ∑ j, total (E i) (F j) u v := by
    let L (i : I) (p : Points U V) := u * (a i p.1 * weight U V p)
    let R (j : J) (p : Points U V) := v * (b j p.2 * weight U V p)
    have bound := collect_mass L R
      (fun i p => mul_nonneg hu (mul_nonneg (ha i p.1) (weight_nn U V p)))
      (fun j p => mul_nonneg hv (mul_nonneg (hb j p.2) (weight_nn U V p)))
    simpa only [total, leftMass, rightMass, weight, L, R, U, V, E, F,
      Finset.sum_mul, Finset.mul_sum] using bound
  obtain ⟨S,hs,upper⟩ := weighted_upper U V hu hv
  refine ⟨S, hs, upper.trans ?_⟩
  rw [show (8 : ℝ) = 4 * 2 by norm_num, mul_assoc]
  refine mul_le_mul_of_nonneg_left (sub.trans ?_) (by norm_num)
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun j _ => weighted_lower (E i) (F j) hu hv (T i j) (ht i j)

end QuantumSpectral
