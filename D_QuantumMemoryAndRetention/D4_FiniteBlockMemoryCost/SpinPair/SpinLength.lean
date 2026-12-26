import SpinSelection
import QuantumCommon.Operational

noncomputable section
namespace SpinGrouped
open Matrix BlockDiagMemory QuantumCommon GroupScales Real
open scoped ComplexOrder MatrixOrder
set_option maxHeartbeats 750000

variable {n m k l : ℕ} {X Y : Matrix (Fin 2) (Fin 2) ℂ}
  {α κ β ε C L p q c s : ℝ}

theorem shorten {hx : IsQuantumState X} {hy : IsQuantumState Y}
    {δ : Bool → ℝ} (hm : m ≤ l) (h : spinOriginal X Y hx hy n l k δ) :
    spinOriginal X Y hx hy n m k δ := by
  let A (i : Bool) := if i then Y else X
  have ht : ∀ i, (A i).trace = 1 := fun i => by cases i; exact hx.2; exact hy.2
  obtain ⟨Φ,hΦ⟩ := discard_power A ht hm
  rw [spin_original_iff] at h ⊢
  obtain ⟨K,rk,out⟩ := h
  refine ⟨Φ.comp K,fun i => (rank_mul_le_right _ _).trans (rk _),fun i => ?_⟩
  rw [CPTPMap.comp_apply]
  have he : Φ.apply (spinPairInput X Y l i) = spinPairInput X Y m i := hΦ i
  rw [← he]
  exact spin_near_map Φ (out i)

def endpoint (α : ℝ) (n : ℕ) := ⌊α*(n:ℝ)^((1:ℝ)/3)⌋₊

theorem endpoint_estimate (ha : 0 < α) (hn : 2 ≤ α*(n:ℝ)^((1:ℝ)/3)) :
    (n:ℝ) / ((endpoint α n:ℝ)^3) ≤ (2/α)^3 := by
  have lo : α*(n:ℝ)^((1:ℝ)/3) < (endpoint α n:ℝ)+1 :=
    Nat.lt_floor_add_one _
  have h : 0 < (endpoint α n:ℝ) := by linarith
  have le : (n:ℝ)^((1:ℝ)/3) ≤ 2/α * (endpoint α n:ℝ) := by
    rw [div_mul_eq_mul_div,le_div_iff₀ ha]
    linarith
  rw [div_le_iff₀ (by positivity),← mul_pow]
  have t := pow_le_pow_left₀ (show 0 ≤ (n:ℝ)^((1:ℝ)/3) by positivity) le 3
  rw [← rpow_mul_natCast (by positivity),show (1:ℝ)/3 * ((3:ℕ):ℝ) = 1 by norm_num,rpow_one] at t
  exact t

/-- Only the shorter loss is presented to the angular analysis. -/
theorem window (hx : IsQuantumState X) (hy : IsQuantumState Y)
    (basis : ∀ r, spinPairExact X Y p q c s r)
    (hp : 0 < p) (hp' : p < 1/2) (hq : 0 < q) (hq' : q < 1/2) (hu : c^2+s^2=1)
    (ha : 0 < α) (hκ : 0 < κ) (he : 0 < ε) (hb : 0 < β) (hC : 0 ≤ C)
    (hm : m ≤ n) (hl : endpoint α n < n)
    (hn : 2 ≤ α*(n:ℝ)^((1:ℝ)/3))
    (hd : scaleStart κ ε β C 6 0 * log ((n:ℝ)+1) ≤ ((n-m:ℕ):ℝ))
    (ht : scaleStart κ ε β C 6 0 * log ((n:ℝ)+1) ≤ (endpoint α n:ℝ))
    (hL : exp (-(n:ℝ)*L) ≤ 1/2)
    (sel : Selection p q c s κ ε β C L n (max m (n-endpoint α n))) :
    ∃ K : ℕ, (K:ℝ) ≤ ((8+64/(κ^2*ε))*(1+(2/α)^3))*(1+(n:ℝ)/((n-m:ℕ):ℝ)^3) ∧
      spinOriginal X Y hx hy n m K (fun _ => exp (-(n:ℝ)*L)) := by
  let l := max m (n-endpoint α n)
  have eq : n-l = min (n-m) (endpoint α n) := by unfold l; omega
  have h₁ : 1 ≤ (n:ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have h₂ : scaleStart κ ε β C 6 0 * log ((n:ℝ)+1) ≤ ((n-l:ℕ):ℝ) := by
    rw [eq,Nat.cast_min]
    exact le_min hd ht
  have fit := sel.conditions hp hp' hq hq' h₁ (by omega) (by omega) hκ hb hC h₂ hL
  obtain ⟨K,width,orig⟩ := fit.physical hx hy basis hp hp' hq hq' hu (exp_pos _).le
    h₁ hκ he hb hC h₂
  refine ⟨K,width.trans ?_,shorten (le_max_left _ _) orig⟩
  change (8+64/(κ^2*ε)) * (1+(n:ℝ)/((n-l:ℕ):ℝ)^3) ≤ _
  rw [mul_assoc,eq]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rcases le_total (n-m) (endpoint α n) with h|h
  · rw [min_eq_left h]
    exact le_mul_of_one_le_left (by positivity) (le_add_of_nonneg_right (by positivity))
  · rw [min_eq_right h]
    exact (add_le_add le_rfl (endpoint_estimate ha hn)).trans
      (le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_right (by positivity)))

end SpinGrouped
