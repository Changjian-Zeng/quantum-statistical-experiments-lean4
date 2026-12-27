import NcPathFrame

namespace NoncommutingTargetRates
open Finset Matrix BlockDiagMemory Real QCert QuantumCommon

variable {m l g h : ℕ} {D I O R U Q : Type}
    [Fintype D] [DecidableEq D] [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O]
    [Fintype R] [DecidableEq R] [Fintype U] [DecidableEq U] [Fintype Q] [DecidableEq Q]
    {M B H E : ℝ}

structure PathCap (D : Type) [Fintype D] (m l g : ℕ) (M E : ℝ) : Prop where
  one : 1 ≤ M
  size : (DimSeries m l (Fintype.card D))^4 *
    (DimSeries m g (DimRate (Fintype.card D) M))^2 ≤ E

theorem path_register_one (m l : ℕ) (Q : Type) [Fintype Q] :
    1 ≤ (Fintype.card (Register m l Q):ℝ) := by
  let _ : Nonempty (Register m l Q) :=
    ⟨⟨⟨∅,by simp⟩,fun i => False.elim (notMem_empty _ i.property)⟩⟩
  exact_mod_cast Fintype.card_pos (α := Register m l Q)

theorem path_series_one (m l : ℕ) (d : ℕ) : 1 ≤ DimSeries m l d := by
  have he := single_le_sum (s := range (l+1))
    (f := fun i => (m.choose i:ℝ) * (d:ℝ)^i) (fun _ _ => by positivity)
    (show 0 ∈ range (l+1) by simp)
  simpa using he

theorem path_register_series (m l d : ℕ) (Q : Type) [Fintype Q] (hd : Fintype.card Q ≤ d) :
    (Fintype.card (Register m l Q):ℝ) ≤ DimSeries m l d := by
  have hu := Nat.cast_le (α := ℝ) |>.mpr (register_dim_le m l Q hd)
  push_cast at hu
  exact hu

omit [DecidableEq D] in
theorem PathCap.reduce (p : PathCap D m l g M E) (x : ℝ) (h : x ≤
    (DimSeries m g (DimRate (Fintype.card D) M))^2) : x ≤ E :=
  h.trans ((le_mul_of_one_le_left (sq_nonneg _) (one_le_pow₀ (path_series_one _ _ _))).trans p.size)

omit [DecidableEq D] [DecidableEq Q] in
theorem PathCap.register (p : PathCap D m l g M E) (Q : Type) [Fintype Q]
    (hd : Fintype.card Q ≤ Fintype.card D) {x : ℝ} (hx : x ≤
      (Fintype.card (Register m l Q):ℝ)^2 * (DimSeries m g (DimRate (Fintype.card D) M))^2) :
    Fintype.card (Register m l Q) * x ≤ E := by
  let r := (Fintype.card (Register m l Q):ℝ)
  have hr : 1 ≤ r := path_register_one m l Q
  have hs : r^3 ≤ (DimSeries m l (Fintype.card D))^4 :=
    (pow_le_pow_right₀ hr (by decide : 3 ≤ 4)).trans
      (pow_le_pow_left₀ (zero_le_one.trans hr) (path_register_series m l _ Q hd) _)
  refine (mul_le_mul_of_nonneg_left hx (Nat.cast_nonneg (α:=ℝ) _)).trans ?_
  rw [← mul_assoc,← pow_succ']
  exact (mul_le_mul_of_nonneg_right hs (sq_nonneg _)).trans p.size

theorem PathCap.plain [Nonempty D] (p : PathCap D m l g M E)
    (A : CPTPMap (Space m D Unit) (Space m D Unit)) (hd : KrausDegree g A.toCPMap) :
    Nu M (SuperMat m D Unit Unit A.toLinearMap) ≤ E := by
  apply p.reduce
  have he := dim_channel_nu p.one A hd
  simp only [Fintype.card_unit,Nat.cast_one,one_pow,one_mul] at he
  exact he

end NoncommutingTargetRates
