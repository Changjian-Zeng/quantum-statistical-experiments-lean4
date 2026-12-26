import QuantumCommon.FcPowFiniteCritical

/-! Diagonal feasibility at the threshold is either absent or eventually
periodic. The period is the least positive gap between feasible lengths. -/
noncomputable section
namespace QuantumCommon
open Matrix QCert BlockDiagMemory Real
open scoped ComplexOrder
set_option maxHeartbeats 1800000

variable {I G : Type} [Fintype I] [DecidableEq I] [Fintype G] [DecidableEq G]
  {X : Fin 2 → Sq I} {Y : Fin 2 → Sq G} {J : Finset (Fin 2)}

variable {P : ℕ → Prop} {a k d : ℕ}

theorem fcLength_repeat (h0 : P 0) (ha : ∀ i j, P i → P j → P (i+j))
    (h : P a) (k : ℕ) : P (a*k) := by
  induction k with
  | zero => simpa using h0
  | succ k ih => rw [Nat.mul_succ]; exact ha _ _ ih h

/-- Two consecutive lengths supply every length from a*(a-1) onward. -/
theorem fcLength_conductor (h0 : P 0) (ha : ∀ i j, P i → P j → P (i+j))
    (h : P a) (g : P (a+1)) (hk : a*(a-1) ≤ k) : P k := by
  by_cases hz : a = 0
  · subst a
    simpa using fcLength_repeat h0 ha g k
  have hp := Nat.pos_of_ne_zero hz
  have hr : k % a ≤ k / a := by
    have he : a - 1 ≤ k / a := (Nat.le_div_iff_mul_le hp).mpr (by rwa [Nat.mul_comm])
    have hl := Nat.mod_lt k hp
    omega
  have e : a*(k/a - k%a) + (a+1)*(k%a) = k := by
    rw [Nat.mul_sub,add_mul,one_mul,← Nat.add_assoc,Nat.sub_add_cancel (Nat.mul_le_mul_left _ hr),
      Nat.add_comm,Nat.mod_add_div]
  exact e ▸ ha _ _ (fcLength_repeat h0 ha h (k/a - k%a)) (fcLength_repeat h0 ha g (k%a))

/-- A least gap divides every feasible length, even before eventual periodicity. -/
theorem fcLength_dvd (h0 : P 0) (ha : ∀ i j, P i → P j → P (i+j))
    (h : P a) (g : P (a+d)) (hd : 0 < d)
    (hm : ∀ i b, 0 < b → P i → P (i+b) → d ≤ b) (hk : P k) : d ∣ k := by
  apply Nat.dvd_of_mod_eq_zero
  by_contra hn
  have hl := fcLength_repeat h0 ha g (k/d)
  have hu := ha _ _ (fcLength_repeat h0 ha h (k/d)) hk
  have he : (a+d)*(k/d) + k%d = a*(k/d)+k := by
    rw [add_mul,Nat.add_assoc,Nat.add_comm (d*(k/d)),Nat.mod_add_div]
  exact (Nat.mod_lt k hd).not_ge (hm _ _ (Nat.pos_of_ne_zero hn) hl (by rwa [he]))

theorem fcLength_period (h0 : P 0) (ha : ∀ i j, P i → P j → P (i+j))
    (hp : ∃ n, 0 < n ∧ P n) :
    ∃ d a : ℕ, 0 < d ∧ P (d*a) ∧ P (d*(a+1)) ∧ (∀ k, P k → d ∣ k) ∧
      ∀ k, d*(a*(a-1)) ≤ k → (P k ↔ d ∣ k) := by
  classical
  have hex : ∃ d, 0 < d ∧ ∃ i, P i ∧ P (i+d) := by
    obtain ⟨n,hn,he⟩ := hp
    exact ⟨n,hn,0,h0,by simpa using he⟩
  let d := Nat.find hex
  obtain ⟨hd,i,hi,hg⟩ := Nat.find_spec hex
  have hm (i b) (hb : 0 < b) (h : P i) (g : P (i+b)) : d ≤ b :=
    Nat.find_min' hex ⟨hb,i,h,g⟩
  have hs (k) : P k → d ∣ k := fcLength_dvd h0 ha hi hg hd hm
  obtain ⟨a,rfl⟩ := hs i hi
  change P (d*a+d) at hg
  rw [← Nat.mul_succ] at hg
  refine ⟨d,a,hd,hi,hg,hs,fun k hk => ⟨hs k,?_⟩⟩
  rintro ⟨b,rfl⟩
  have hh : a*(a-1) ≤ b := Nat.le_of_mul_le_mul_left hk hd
  exact fcLength_conductor (P := fun j => P (d*j)) (by simpa using h0)
    (fun u v hu hv => by rw [Nat.mul_add]; exact ha _ _ hu hv) hi hg hh

end QuantumCommon
