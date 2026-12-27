import CatRates

namespace LinearPreparation

variable {T W : Type} [Fintype T] [Nonempty T] [DecidableEq T] [Fintype W]

theorem noise_inverse (p : T → W → ℝ) (g : W → T) {e : ℝ}
    (hp : ∀ i x, 0 ≤ p i x) (hs : ∀ i, ∑ x, p i x = 1)
    (he : 0 ≤ e) (he' : e ≤ 1/4)
    (herr : ∀ i, (∑ x, if g x = i then 0 else p i x) ≤ e) :
    ∃ R : T → T → ℝ, (∀ i j, ∑ x, p i x * R (g x) j = if i = j then 1 else 0) ∧
      (∀ i, ∑ j, R i j = 1) ∧
      (∀ i j, -(4 * e) ≤ R i j - (if i = j then 1 else 0)) := by
  let P : (T → ℝ) →ₗ[ℝ] (T → ℝ) := {
    toFun := fun v i => ∑ x, p i x * v (g x)
    map_add' := by
      intro v w
      ext i
      simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
    map_smul' := by
      intro c v
      ext i
      simp only [Pi.smul_apply, RingHom.id_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl (fun _ _ => by ring) }
  have diff (v : T → ℝ) (M : ℝ) (hm : 0 ≤ M) (h : ∀ i, |v i| ≤ M) (i : T) :
      |v i - P v i| ≤ e * (2*M) := by
    calc
      _ = |∑ x, p i x * (v i - v (g x))| := by
        simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hs i, one_mul]
        rfl
      _ ≤ ∑ x, |p i x * (v i - v (g x))| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ x, (if g x = i then 0 else p i x) * (2*M) := by
        refine Finset.sum_le_sum (fun x _ => ?_)
        by_cases hx : g x = i
        · simp [hx]
        rw [ite_eq_right hx, abs_mul, abs_of_nonneg (hp i x)]
        exact mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (by linarith [h i, h (g x)]))
          (hp i x)
      _ ≤ e * (2*M) := by
        rw [← Finset.sum_mul]
        exact mul_le_mul (herr i) le_rfl (by positivity) he
  have bound (v : T → ℝ) (r : ℝ) (hr : ∀ i, |P v i| ≤ r) (i : T) : |v i| ≤ 2*r := by
    obtain ⟨a, _, ha⟩ := Finset.exists_max_image Finset.univ (fun j => |v j|) Finset.univ_nonempty
    have hv (j : T) : |v j| ≤ |v a| := ha j (Finset.mem_univ _)
    have hu := (abs_sub_abs_le_abs_sub (v a) (P v a)).trans
      (diff v _ (abs_nonneg _) hv a)
    refine (hv i).trans ?_
    linarith [hr a, mul_le_mul_of_nonneg_right he' (abs_nonneg (v a))]
  have hi : Function.Injective P := by
    apply (injective_iff_map_eq_zero P).mpr
    intro v hv
    funext i
    have h := bound v 0 (by simp [hv]) i
    exact abs_nonpos_iff.mp (by simpa using h)
  let d := fun j i : T => if i = j then (1 : ℝ) else 0
  choose Q hQ using (fun j => LinearMap.surjective_of_injective hi (d j))
  have all : ∑ j, Q j = (fun _ => (1 : ℝ)) := by
    apply hi
    rw [map_sum]
    funext i
    rw [Finset.sum_apply]
    simp only [hQ, d, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    change 1 = ∑ x, p i x * 1
    simp [hs]
  refine ⟨fun i j => Q j i, fun i j => congrFun (hQ j) i, ?_, ?_⟩
  · intro i
    simpa only [Finset.sum_apply] using congrFun all i
  intro i j
  have h : ∀ t, |P (Q j) t| ≤ 1 := by
    intro t
    rw [hQ]
    unfold d
    split <;> norm_num
  have hx (t : T) : |Q j t| ≤ 2 := by simpa using bound (Q j) 1 h t
  have hu := diff (Q j) 2 (by norm_num) hx i
  rw [hQ] at hu
  change -(4 * e) ≤ Q j i - d j i
  linarith [(abs_le.mp hu).1]

end LinearPreparation
