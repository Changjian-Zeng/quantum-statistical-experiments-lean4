import DimensionBound

noncomputable section
namespace ExteriorPowers
open Filter Topology

theorem actual_pair {I : Type*} {a b d z w : ℝ} {u v : I → ℝ}
    (hb : 0 < b) (hd : 0 < d)
    (pair : (z, w) ∈ closure (Set.range (fun i => (u i, v i))))
    (h : (a / b) * z * w / d ≤ 1) :
    ∃ i, a * u i * v i ≤ (2 * d) * b := by
  let U : Set (ℝ × ℝ) := {t | a * t.1 * t.2 < (2 * d) * b}
  have op : IsOpen U :=
    isOpen_lt ((continuous_const.mul continuous_fst).mul continuous_snd) continuous_const
  have mem : (z, w) ∈ U := by
    change a * z * w < (2 * d) * b
    rw [div_le_iff₀ hd, one_mul, div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_iff₀ hb] at h
    linarith only [h, mul_pos hd hb]
  obtain ⟨_, bound, i, rfl⟩ := mem_closure_iff.mp pair U op mem
  exact ⟨i, le_of_lt bound⟩

theorem limit_control {I : Type*} {l : Filter I} [l.NeBot] {a b d z w : ℝ} {u v : I → ℝ}
    (hb : 0 < b) (hd : 0 < d) (hu : Tendsto u l (𝓝 z)) (hv : Tendsto v l (𝓝 w))
    (h : (a / b) * z * w / d ≤ 1) :
    ∃ i, a * u i * v i ≤ (2 * d) * b := by
  apply actual_pair hb hd _ h
  exact mem_closure_of_tendsto (hu.prodMk_nhds hv) (Eventually.of_forall fun i => ⟨i, rfl⟩)

end ExteriorPowers
#print axioms ExteriorPowers.actual_pair
#print axioms ExteriorPowers.limit_control
