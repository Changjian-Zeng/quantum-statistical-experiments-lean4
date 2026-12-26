import QuantumCommon.OrderShortSine

/-! Optimality only in the specified path-splitting mechanism. An
arbitrary quantum auxiliary may violate these edge inequalities. -/
namespace QuantumCommon
open Real
set_option maxHeartbeats 1500000

theorem short_sine_bound {D : ℕ} (hd : 2 ≤ D)
    {x : ℝ} {p t : Fin D → ℝ} (hp : ∀ i, 0 < p i)
    (h0 : ∀ i, i.val=0 → t i=0) (h1 : ∀ i, i.val+1=D → t i=1)
    (h : ∀ i j : Fin D, i.val+1=j.val →
      x*p j*t j ≤ (1/5)*p i ∧ x*p i*(1-t i) ≤ (4/5)*p j) :
    x ≤ 4/5*cos (π/((D:ℝ)+1)) := by
  let c := 4/5*cos (π/((D:ℝ)+1))
  obtain ⟨_,u,_,v,hu,_,_,_,_,hL,hR,he⟩ := short_sine_eq hd
  have hne : Finset.univ.Nonempty (α := Fin D) := ⟨⟨0,by omega⟩,Finset.mem_univ _⟩
  obtain ⟨i,_,hi⟩ := Finset.exists_max_image Finset.univ (fun k => p k/u k) hne
  let b := p i/u i
  have hb : 0 ≤ b := (div_pos (hp i) (hu i)).le
  have e : b*u i = p i := div_mul_cancel₀ _ (hu i).ne'
  have hmax (k : Fin D) : p k ≤ b*u k := (div_le_iff₀ (hu k)).mp (hi k (Finset.mem_univ k))
  have hleft : x*p i*t i ≤ b*(c*u i*v i) := by
    by_cases hi' : i.val = 0
    · rw [h0 i hi',hL i hi',mul_zero,mul_zero,mul_zero]
    let k : Fin D := ⟨i.val-1,by omega⟩
    have hk : k.val+1=i.val := by unfold k; simp; omega
    have he' : c*u i*v i = (1/5)*u k := (he k i hk).1
    rw [he',mul_left_comm b]
    exact (h k i hk).1.trans (mul_le_mul_of_nonneg_left (hmax k) (by norm_num))
  have hright : x*p i*(1-t i) ≤ b*(c*u i*(1-v i)) := by
    by_cases hi' : i.val+1 = D
    · rw [h1 i hi',hR i hi',sub_self,mul_zero,mul_zero,mul_zero]
    let k : Fin D := ⟨i.val+1,by omega⟩
    have he' : c*u i*(1-v i) = (4/5)*u k := (he i k rfl).2.2.1
    rw [he',mul_left_comm b]
    exact (h i k rfl).2.trans (mul_le_mul_of_nonneg_left (hmax k) (by norm_num))
  apply le_of_mul_le_mul_right _ (hp i)
  calc
    x*p i = x*p i*t i + x*p i*(1-t i) := by ring
    _ ≤ b*(c*u i*v i) + b*(c*u i*(1-v i)) := add_le_add hleft hright
    _ = c*(b*u i) := by ring
    _ = c*p i := by rw [e]

def shortPathScales (D : ℕ) : Set ℝ :=
  {x | x ∈ Set.Ioo (0:ℝ) 1 ∧ ∃ p q t : Fin D → ℝ,
      (∀ i, 0 < p i) ∧ (∀ i, 0 < q i) ∧ (∑ i, p i) = 1 ∧ (∑ i, q i) = 1 ∧
      (∀ i, t i ∈ Set.Icc (0:ℝ) 1) ∧ (∀ i, i.val=0 → t i=0) ∧
      (∀ i, i.val+1=D → t i=1) ∧
      ∀ i j : Fin D, i.val+1=j.val →
        x*p j*t j ≤ (1/5)*p i ∧ x*q j*t j ≤ (4/5)*q i ∧
        x*p i*(1-t i) ≤ (4/5)*p j ∧ x*q i*(1-t i) ≤ (1/5)*q j}

theorem short_sine_optimal {D : ℕ} (hd : 2 ≤ D) :
    IsGreatest (shortPathScales D) (4/5*cos (π/((D:ℝ)+1))) := by
  refine ⟨short_sine hd,?_⟩
  rintro x ⟨_,p,q,t,hp,_,_,_,_,h0,h1,h⟩
  exact short_sine_bound hd hp h0 h1 fun i j he =>
    ⟨(h i j he).1,(h i j he).2.2.1⟩

end QuantumCommon
