import OrbitCeiling
import Commuting

noncomputable section
namespace LieMemory

variable {d : ℕ}

def level (i : Fin d) : ℝ := ((d:ℝ)^2+1) * (i.val:ℝ) + (i.val:ℝ)^2

theorem level_rise {i j : Fin d} (h : i < j) : 0 < level j - level i := by
  have h' : (i.val:ℝ) < j.val := by exact_mod_cast h
  have b : (i.val:ℝ)^2 ≤ (j.val:ℝ)^2 := by gcongr
  exact sub_pos.mpr (add_lt_add_of_lt_of_le
    (mul_lt_mul_of_pos_left h' (by positivity : 0 < (d:ℝ)^2+1)) b)

theorem level_compare {i j k l : Fin d} (h : j.val + k.val < l.val + i.val) (hkl : k < l) :
    level j - level i < level l - level k := by
  have a : (j.val:ℝ) + k.val + 1 ≤ l.val + (i.val:ℝ) := by exact_mod_cast h
  have b := mul_le_mul_of_nonneg_left a (by positivity : 0 ≤ (d:ℝ)^2+1)
  have jle : (j.val:ℝ)^2 ≤ (d:ℝ)^2 := by gcongr; exact j.isLt.le
  have kl : (k.val:ℝ)^2 ≤ (l.val:ℝ)^2 := by
    gcongr
    exact le_of_lt hkl
  unfold level
  linarith only [b,jle,kl,sq_nonneg (i.val:ℝ)]

theorem separated_levels (d : ℕ) : ∃ s : Fin d → ℝ,
    (∀ e : Edge d, s e.val.1 - s e.val.2 ≠ 0) ∧
    Function.Injective (fun e : Edge d => (s e.val.1 - s e.val.2)^2) := by
  refine ⟨level,fun e => (sub_neg.mpr (sub_pos.mp (level_rise e.property))).ne,?_⟩
  rintro ⟨⟨i,j⟩,hij⟩ ⟨⟨k,l⟩,hkl⟩ he
  change i < j at hij
  change k < l at hkl
  change (level i - level j)^2 = (level k - level l)^2 at he
  rw [sub_sq_comm (level i),sub_sq_comm (level k)] at he
  have eq := (sq_eq_sq₀ (level_rise hij).le (level_rise hkl).le).mp he
  have gaps : j.val + k.val = l.val + i.val := by
    rcases lt_trichotomy (j.val + k.val) (l.val + i.val) with h|h|h
    · exact (ne_of_lt (level_compare h hkl) eq).elim
    · exact h
    exact (ne_of_lt (level_compare h hij) eq.symm).elim
  have ga : (j.val:ℝ) + k.val = (l.val:ℝ) + i.val := by exact_mod_cast gaps
  have ge : (j.val:ℝ) - i.val = (l.val:ℝ) - k.val := by linarith
  have form (a b : Fin d) :
      level b - level a = ((b.val:ℝ)-a.val) * (((d:ℝ)^2+1) + b.val + a.val) := by
    unfold level
    ring
  rw [form,form,ge] at eq
  have pos : (k.val:ℝ) < l.val := by exact_mod_cast hkl
  have sum := mul_left_cancel₀ (sub_pos.mpr pos).ne' eq
  have ei : (i.val:ℝ) = k.val := by linarith
  have ej : (j.val:ℝ) = l.val := by linarith
  exact Subtype.ext (Prod.ext (Fin.ext (by exact_mod_cast ei)) (Fin.ext (by exact_mod_cast ej)))

theorem singleton_exponent (X : Fin 1 → Space d) (a : Fin 1) :
    exponent X a = 0 := by
  apply commuting_exponent
  intro i j
  rw [Subsingleton.elim i j]

end LieMemory
