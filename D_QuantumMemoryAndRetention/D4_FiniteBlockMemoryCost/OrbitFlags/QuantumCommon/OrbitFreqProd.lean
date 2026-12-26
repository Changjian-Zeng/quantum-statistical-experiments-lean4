import QuantumCommon.OrbitFreq

/-! Extract the extreme binary transition in a product orbit. The
auxiliary transition may be degenerate and is selected on the support. -/
namespace QuantumCommon
open Matrix
open scoped Kronecker

variable {τ : Type} [Fintype τ] {n : ℕ} {p : Fin 2 → ℝ}

private theorem orbit_aux_max {S : Matrix τ τ ℂ} (hs : S ≠ 0) (d : τ → ℝ) :
    ∃ q : ℝ, (∃ a b, S a b ≠ 0 ∧ d a / d b = q) ∧
      ∀ a b, S a b ≠ 0 → d a / d b ≤ q := by
  classical
  let s := Finset.univ.filter (fun ab : τ × τ => S ab.1 ab.2 ≠ 0)
  have hn : s.Nonempty := by
    by_contra he
    apply hs
    ext a b
    by_contra h
    exact he ⟨(a,b),Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩⟩
  obtain ⟨⟨a,b⟩,hab,hmax⟩ := Finset.exists_max_image s (fun ab => d ab.1 / d ab.2) hn
  refine ⟨d a / d b,⟨a,b,(Finset.mem_filter.mp hab).2,rfl⟩,?_⟩
  exact fun i j hij => hmax (i,j) (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hij⟩)

private theorem orbit_joint_ratio (hp : 0 < p 1) (hlt : p 1 < p 0)
    (x y : Fin n → Fin 2) {r q : ℝ} (hr : 0 < r) (hq : r ≤ q) :
    ((∏ i, p (x i) / p (y i)) * r = (p 0 / p 1) ^ n * q) ↔
      (x = (fun _ => 0) ∧ y = (fun _ => 1)) ∧ r = q := by
  obtain ⟨hle,heq⟩ := orbit_ratio_max hp hlt x y
  have hpos : 0 < (p 0 / p 1) ^ n := pow_pos (div_pos (hp.trans hlt) hp) _
  constructor
  · intro h
    have hw := hle.eq_or_lt.resolve_right (fun hw =>
      ((mul_lt_mul_of_pos_right hw hr).trans_le (mul_le_mul_of_nonneg_left hq hpos.le)).ne h)
    rw [hw] at h
    exact ⟨heq.mp hw,mul_left_cancel₀ hpos.ne' h⟩
  · rintro ⟨h,rfl⟩
    rw [heq.mpr h]

/-- A single nonzero auxiliary matrix works for all commuting operators. -/
theorem orbit_extreme_prod_commute (hp : 0 < p 1) (hlt : p 1 < p 0)
    {d : τ → ℝ} (hd : ∀ a, 0 < d a)
    {R : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ} {S : Matrix τ τ ℂ}
    (M : ℕ → Matrix ((Fin n → Fin 2) × τ) ((Fin n → Fin 2) × τ) ℂ)
    (hm : ∀ t x y a b, M t (x,a) (y,b) =
      (↑((∏ i, p (x i) / p (y i)) * (d a / d b)) : ℂ) ^ t * (R x y * S a b))
    (hr : R (fun _ => 0) (fun _ => 1) ≠ 0) (hs : S ≠ 0) :
    ∃ T : Matrix τ τ ℂ, T ≠ 0 ∧
      ∀ L : Matrix ((Fin n → Fin 2) × τ) ((Fin n → Fin 2) × τ) ℂ,
      (∀ t, L * M t = M t * L) →
        L * (Matrix.single (fun _ => 0) (fun _ => 1) 1 ⊗ₖ T) =
          (Matrix.single (fun _ => 0) (fun _ => 1) 1 ⊗ₖ T) * L := by
  classical
  obtain ⟨q,⟨u,v,huv,hq⟩,hmax⟩ := orbit_aux_max hs d
  let z : Fin n → Fin 2 := fun _ => 0
  let o : Fin n → Fin 2 := fun _ => 1
  let T := Matrix.of fun a b => if d a / d b = q then R z o * S a b else 0
  have ht : T ≠ 0 := by
    intro h
    have hz := congrArg (fun A : Matrix τ τ ℂ => A u v) h
    change T u v = 0 at hz
    rw [show T u v = R z o * S u v by simp only [T, Matrix.of_apply,hq,ite_true]] at hz
    exact mul_ne_zero hr huv hz
  refine ⟨T,ht,?_⟩
  intro L hc
  let c : ((Fin n → Fin 2) × τ) → ((Fin n → Fin 2) × τ) → ℂ :=
    fun x y => (↑((∏ i, p (x.1 i) / p (y.1 i)) * (d x.2 / d y.2)) : ℂ)
  let δ : ℂ := (↑((p 0 / p 1) ^ n * q) : ℂ)
  have hm' (t x y) : M t x y = c x y ^ t * (R ⊗ₖ S) x y := by
    exact hm t x.1 y.1 x.2 y.2
  have he : Matrix.of (fun x y => if c x y = δ then (R ⊗ₖ S) x y else 0) =
      Matrix.single z o 1 ⊗ₖ T := by
    ext ⟨x,a⟩ ⟨y,b⟩
    rw [Matrix.of_apply,kronecker_apply,kronecker_apply,Matrix.single_apply]
    by_cases hab : S a b = 0
    · simp [T,hab]
    have hiff : c (x,a) (y,b) = δ ↔ (x = z ∧ y = o) ∧ d a / d b = q :=
      Complex.ofReal_inj.trans (orbit_joint_ratio hp hlt x y (div_pos (hd a) (hd b))
        (hmax a b hab))
    simp only [hiff]
    by_cases hh : x = z ∧ y = o
    · simp [hh.1,hh.2,T]
    · have hn : ¬(z = x ∧ o = y) := fun h => hh ⟨h.1.symm,h.2.symm⟩
      simp [hh,hn]
  rw [← he]
  exact orbit_frequency_commute c δ M hm' hc

end QuantumCommon
