import QuantumCommon.Pairs

/-! Exact finite tests B02 and C02 (second example). -/
noncomputable section
namespace QuantumCommon

def bx : Fin 2 → ℝ := ![1,0]
def bz : Fin 2 → ℝ := ![1/2,1/2]
def bp : Fin 2 → ℝ := ![1/4,3/4]
def bq : Fin 2 → ℝ := ![1/64,63/64]

def cx : Fin 3 → ℝ := ![1/2,1/2,0]
def cz : Fin 3 → ℝ := ![3/20,3/20,7/10]
def cp : Fin 3 → ℝ := ![9/10,1/10,0]
def cq : Fin 3 → ℝ := ![6/25,6/25,13/25]

theorem b02_data : ProportionalPair bx bz bp bq (1/2) 16 := by
  constructor
  case attained => exact ⟨0, by norm_num [bq], by norm_num [bp,bq]⟩
  all_goals first
    | (intro i; fin_cases i <;> norm_num [bx,bz,bp,bq])
    | norm_num [bx,bz,bp,bq,Fin.sum_univ_two]

theorem c02_data : ProportionalPair cx cz cp cq (3/10) (15/4) := by
  constructor
  case attained => exact ⟨0, by norm_num [cq], by norm_num [cp,cq]⟩
  all_goals first
    | (intro i; fin_cases i <;> norm_num [cx,cz,cp,cq])
    | norm_num [cx,cz,cp,cq,Fin.sum_univ_three]

theorem b02_exact (n m : ℕ) :
    Exact (twoRows bx bz n) (twoRows bp bq m) ↔ 4*m ≤ n :=
  (proportional_iff b02_data n m).trans (quarter_iff n m)

theorem b02_classical (n m : ℕ) :
    ViaMemory 1 (twoRows bx bz n) (twoRows bp bq m) ↔ 4*m ≤ n :=
  (proportional_memory_iff b02_data n m).trans (quarter_iff n m)

theorem b02_rate :
    IsLUB {v : ℝ | ∃ n m : ℕ, 0 < n ∧ Exact (twoRows bx bz n) (twoRows bp bq m) ∧
      v = (m:ℝ)/n} (1/4) := by
  constructor
  · rintro v ⟨n,m,hn,h,rfl⟩
    have h' : (4:ℝ)*m ≤ n := by exact_mod_cast (b02_exact n m).mp h
    rw [div_le_iff₀ (by exact_mod_cast hn : (0:ℝ) < n)]
    linarith
  · intro v hv
    apply hv
    exact ⟨4,1,by decide,(b02_exact 4 1).mpr (by decide),by norm_num⟩

theorem c02_exact (n m : ℕ) :
    Exact (twoRows cx cz n) (twoRows cp cq m) ↔ (3/10:ℝ)^n * (15/4)^m ≤ 1 :=
  proportional_iff c02_data n m

theorem c02_classical (n m : ℕ) :
    ViaMemory 1 (twoRows cx cz n) (twoRows cp cq m) ↔ (3/10:ℝ)^n * (15/4)^m ≤ 1 :=
  proportional_memory_iff c02_data n m

theorem c02_yield (n m : ℕ) :
    Exact (twoRows cx cz n) (twoRows cp cq m) ↔
    m ≤ ⌊(n:ℝ) * Real.log (10/3) / Real.log (15/4)⌋₊ := by
  rw [proportional_yield c02_data]
  norm_num

theorem c02_rate :
    IsLUB {v : ℝ | ∃ n m : ℕ, 0 < n ∧ Exact (twoRows cx cz n) (twoRows cp cq m) ∧
      v = (m:ℝ)/n} (Real.log (10/3) / Real.log (15/4)) := by
  simpa only [show (1:ℝ)/(3/10) = 10/3 by norm_num] using proportional_rate c02_data

end QuantumCommon
