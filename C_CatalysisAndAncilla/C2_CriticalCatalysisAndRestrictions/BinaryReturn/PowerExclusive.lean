import PowerRead

noncomputable section
namespace FlagPowers
open Matrix QuantumFlags FlagSlopes FlagCompletion FlagAngles FlagMixture Real
open scoped ComplexOrder MatrixOrder Kronecker
set_option maxHeartbeats 1800000

variable {I O : Type} [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O]
  {X Y E : Matrix I I ℂ} {A V S T G H : Matrix O O ℂ} {s P θ : ℝ} {χ : ℝ → ℝ}

theorem exclusive (d : Detect X Y E θ) (hx : X.PosSemidef) (hy : Y.PosSemidef)
    (tx : X.trace = 1) (ty : Y.trace = 1)
    (hs : S.PosSemidef) (ht : T.PosSemidef)
    (hv : V.PosSemidef) (tv : V.trace = 1) (vs : V ≤ S) (vt : V ≤ T)
    (ha : A.PosSemidef) (ta : A.trace = 1) {c : ℝ} (p : 0 ≤ c) (a : A ≤ c • S)
    (n : Normal χ) (g : G.PosSemidef) (h : H.PosSemidef) (l : 0 ≤ s) (r : s < 1)
    (bound : Bound X Y S T G H χ s P) :
    P ≤ (if s = 0 then θ*(G*A).trace.re else 0) +
      ((1-θ)*(G*V).trace.re + (H*V).trace.re) := by
  let R := (I × Bool) × (Bool × O)
  let K := send E A
  let L := send (1-E) V
  let M : R ⊕ R → Matrix (Bool × O) (I × Bool) ℂ := Sum.elim K L
  have e := (sub_nonneg.mpr d.cap).posSemidef
  have tp : ∑ z, (M z)ᴴ * M z = 1 := by
    simp only [M,K,L,R,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,send_gram d.good ha ta,
      send_gram e hv tv,← add_kronecker,add_sub_cancel,one_kronecker_one]
  have a₀ := send_action d.good ha X d.left
  have a₁ := send_action d.good ha Y (t := 0) (by rw [d.right,Complex.ofReal_zero])
  have b₀ := send_action e hv X (t := 1-θ) (by
    rw [Matrix.mul_sub,Matrix.mul_one,trace_sub,tx,d.left,Complex.ofReal_sub,Complex.ofReal_one])
  have b₁ := send_action e hv Y (t := 1) (by
    rw [Matrix.mul_sub,Matrix.mul_one,trace_sub,ty,d.right,sub_zero,Complex.ofReal_one])
  have m₀ (i : R ⊕ R) : lands S north (branch X north (M i)) := by
    cases i with
    | inl z => exact read_range hx a₀ hs (θ*c) (mul_nonneg d.pos.le p) (by rw [mul_smul]; exact smul_le_smul_of_nonneg_left a d.pos.le) z
    | inr z => exact read_range hx b₀ hs (1-θ) (sub_nonneg.mpr d.small.le) (smul_le_smul_of_nonneg_left vs (sub_nonneg.mpr d.small.le)) z
  have m₁ (i : R ⊕ R) : lands T north (branch Y north (M i)) := by
    cases i with
    | inl z => exact read_range hy a₁ ht 0 le_rfl (by rw [zero_smul,zero_smul]) z
    | inr z => exact read_range hy b₁ ht 1 zero_le_one (by rwa [one_smul,one_smul]) z
  have f : ‖rayInner north north‖ = 1 := by rw [north_unit,norm_one]
  have u := bound (R ⊕ R) north north (fun _ => north) (fun _ => north) M
    north_unit north_unit (by rw [north_unit]; exact one_ne_zero) f.le (by rw [f,n.unit]; norm_num)
    (fun _ => north_unit) (fun _ => north_unit) (fun _ => by rw [north_unit]; exact one_ne_zero)
    (fun _ => f.le) tp m₀ m₁
  simp only [f,n.unit,one_mul,Fintype.sum_sum_type,M,Sum.elim_inl,Sum.elim_inr] at u
  exact u.trans (add_le_add (success hy h a₀ a₁ G).le (failure hx hy g h l r b₀ b₁))

theorem flip {s : ℝ} (p : 0 < s) (q : s < 1)
    (bound : Bound X Y S T G H χ s P) :
    Bound Y X T S H G χ (1-s) P := by
  intro R fr x y u v K hx hy nz c w hu hv hn hd tp a b
  have e (z t : Bool → ℂ) : ‖rayInner t z‖ = ‖rayInner z t‖ := by
    rw [inner_swap,norm_star]
  have z := bound R y x v u K hy hx (by rw [inner_swap]; exact star_ne_zero.mpr nz)
    (by rwa [e x y]) (by rwa [e x y]) hv hu
    (fun i => by rw [inner_swap]; exact star_ne_zero.mpr (hn i))
    (fun i => by rw [e (u i) (v i)]; exact hd i) tp b a
  have r (a b : ℝ) : score (1-s) b a = score s a b := by
    rw [score,score,ite_eq_right (sub_pos.mpr q).ne',ite_eq_right p.ne',
      sub_sub_cancel,mul_comm (b^s),mul_comm (s^s)]
  simp only [e x y,show ∀ i, ‖rayInner (v i) (u i)‖ = ‖rayInner (u i) (v i)‖ from
    fun _ => e _ _] at z
  simp only [r]
  exact z

end FlagPowers
