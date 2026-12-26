import ClusterBranch
noncomputable section
namespace SpectralPairs
open Filter Topology

structure DoubleCluster (v w a b d e g : ℝ) (x y z : ℕ → ℝ) : Prop where
  pv : 0 < v
  pw : 0 < w
  pb : 0 < b
  pd : 0 < d
  pg : 0 < g
  px : ∀ j, 0 < x j
  py : ∀ j, 0 < y j
  pz : ∀ j, 0 < z j
  tr : ∀ j : ℕ, v^j*(x j+y j)+w^j*z j = v^j*a+w^j*b
  sc : ∀ j : ℕ, (v^j)^2*(x j*y j)+v^j*w^j*((x j+y j)*z j) =
    (v^j)^2*d+v^j*w^j*e
  dt : ∀ j, x j*y j*z j = g

variable {v w a b d e g : ℝ} {x y z : ℕ → ℝ}

theorem upper_cluster (h : DoubleCluster v w a b d e g x y z)
    (ord : ∀ j, y j ≤ x j ∧ w^j*z j ≤ v^j*y j) :
    Cluster (w/v) a b d e g x y z := by
  intro j
  have hv := pow_pos h.pv j
  refine ⟨h.px j,h.py j,h.pz j,(ord j).1,?_,?_,?_,h.dt j⟩
  · rw [div_pow,div_mul_eq_mul_div,div_le_iff₀ hv,mul_comm (y j)]
    exact (ord j).2
  · rw [div_pow]
    field_simp
    linear_combination h.tr j
  · rw [div_pow]
    field_simp
    apply mul_left_cancel₀ hv.ne'
    linear_combination h.sc j

theorem lower_cluster (h : DoubleCluster v w a b d e g x y z)
    (ord : ∀ j, x j ≤ y j ∧ v^j*y j ≤ w^j*z j) :
    Cluster (v/w) (e/g) (d/g) (b/g) (a/g) g⁻¹
      (fun j => (x j)⁻¹) (fun j => (y j)⁻¹) (fun j => (z j)⁻¹) := by
  intro j
  have hv := pow_pos h.pv j
  have hw := pow_pos h.pw j
  have hx := h.px j
  have hy := h.py j
  have hz := h.pz j
  refine ⟨inv_pos.mpr hx,inv_pos.mpr hy,inv_pos.mpr hz,
    by simpa only [one_div] using one_div_le_one_div_of_le hx (ord j).1,?_,?_,?_,?_⟩
  · rw [div_pow]
    field_simp
    exact (ord j).2
  · rw [div_pow,← h.dt j]
    field_simp
    apply mul_left_cancel₀ hv.ne'
    linear_combination h.sc j
  · rw [div_pow,← h.dt j]
    field_simp
    linear_combination h.tr j
  · rw [← h.dt j]
    field_simp

end SpectralPairs