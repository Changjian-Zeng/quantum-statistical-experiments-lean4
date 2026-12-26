import PowerColumn

noncomputable section
namespace FlagPowers
open Matrix QuantumFlags FlagSlopes FlagCompletion FlagAngles
open scoped ComplexOrder MatrixOrder Kronecker
set_option maxHeartbeats 1600000

variable {I O J R : Type} [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O]
  [Fintype J] [Fintype R] {X Y : Matrix I I ℂ} {U V : Matrix O O ℂ}
  {K : J → J → R → Matrix (Bool × O) (I × Bool) ℂ}
  {a b : J → ℝ} {u v : J → Bool → ℂ}

theorem replace_row (h : Row a (input X u) (output U u) K)
    (hx : X.PosSemidef) (hu : ∀ k, rayInner (u k) (u k) = 1)
    (tx : X.trace = 1) (tu : U.trace = 1)
    (w : J → Bool → ℂ) (hw : ∀ k, rayInner (w k) (w k) = 1)
    {D : Type} [Fintype D]
    (L : J → D → Matrix (J × R × Bool × O) (I × Bool) ℂ)
    (tp : ∀ j, ∑ z, (L j z)ᴴ * L j z = 1)
    (g : ∀ j, let M := stack (placed (stripped X (u j) (K j) u) w)
      applyFamily (L j) (column X (w j) * (column X (w j))ᴴ) = M * Mᴴ) :
    Row a (input X w) (output U w) (fun j => take (L j)) := by
  refine ⟨h.weights,fun j => hx.kronecker (posSemidef_vecMulVec_self_star _),
    fun j _ => by rw [input,trace_kronecker,tx,ray_trace (hw j),one_mul],
    fun k _ => by rw [output,trace_kronecker,tu,ray_trace (hw k),one_mul],
    fun j => take_tp _ (tp j),?_⟩
  intro k
  let F := rayOut O (w k) * (rayOut O (u k))ᴴ
  have e (j : J) : applyFamily (take (L j) k) (input X w j) =
      F * applyFamily (K j k) (input X u j) * Fᴴ := by
    have gg := g j
    dsimp only at gg
    rw [input,← column_state hx,take_action (L j) _ _ gg k,applyFamily,Matrix.mul_sum,Matrix.sum_mul]
    refine Finset.sum_congr rfl fun r _ => ?_
    simp only [placed,stripped,F,conjTranspose_mul,Matrix.mul_assoc]
    simp only [← Matrix.mul_assoc (column X (u j)) (column X (u j))ᴴ,
      column_state hx,input]
  have f : F * output U u k * Fᴴ = output U w k := by
    have c : F * rayOut O (u k) = rayOut O (w k) := by
      rw [show F = rayOut O (w k) * (rayOut O (u k))ᴴ from rfl,Matrix.mul_assoc,rayOut_inner,hu,one_smul,Matrix.mul_one]
    rw [output,← expand,← Matrix.mul_assoc,← Matrix.mul_assoc,c,Matrix.mul_assoc,
      ← conjTranspose_mul,c,expand]
    rfl
  simp only [e]
  have y := congrArg (fun Z => F * Z * Fᴴ) (h.act k)
  simpa only [Matrix.mul_sum,Matrix.sum_mul,Matrix.mul_smul,Matrix.smul_mul,f] using y

theorem replace_pairs [Nonempty J] (l : Row a (input X u) (output U u) K)
    (r : Row b (input Y v) (output V v) K)
    (hx : X.PosSemidef) (hy : Y.PosSemidef)
    (tx : X.trace = 1) (ty : Y.trace = 1) (tu : U.trace = 1) (tv : V.trace = 1)
    (pa : ∀ j, 0 < a j) (pb : ∀ j, 0 < b j)
    (hu : ∀ k, rayInner (u k) (u k) = 1) (hv : ∀ k, rayInner (v k) (v k) = 1)
    (w z : J → Bool → ℂ)
    (hw : ∀ k, rayInner (w k) (w k) = 1) (hz : ∀ k, rayInner (z k) (z k) = 1)
    (c : ℂ) (s : ∀ k, rayInner (w k) (z k) = c * rayInner (u k) (v k)) :
    ∃ M : J → J → (R × (Unit ⊕ I × Bool)) → Matrix (Bool × O) (I × Bool) ℂ,
      Row a (input X w) (output U w) M ∧ Row b (input Y z) (output V z) M := by
  classical
  have no : Nonempty O := by
    by_contra h
    let _ : IsEmpty O := ⟨fun i => h ⟨i⟩⟩
    simp [Matrix.trace] at tu
  obtain ⟨o⟩ := no
  have nr : Nonempty R := by
    by_contra h
    let _ : IsEmpty R := ⟨fun i => h ⟨i⟩⟩
    obtain ⟨j⟩ := (inferInstance : Nonempty J)
    have a := l.rows j
    have t := pa j
    simp [flux,applyFamily] at a
    exact t.ne' a.symm
  obtain ⟨r₀⟩ := nr
  let A := fun j => stripped X (u j) (K j) u
  let B := fun j => stripped Y (v j) (K j) v
  let C := fun j => stack (placed (A j) w)
  let D := fun j => stack (placed (B j) z)
  have produce (j : J) :
      ∃ L : Unit ⊕ I × Bool → Matrix (J × R × Bool × O) (I × Bool) ℂ,
        (∑ t, (L t)ᴴ * L t = 1) ∧
        applyFamily L (column X (w j) * (column X (w j))ᴴ) = C j * (C j)ᴴ ∧
        applyFamily L (column Y (z j) * (column Y (z j))ᴴ) = D j * (D j)ᴴ := by
    have a := restore hx (u j) (K j) u hu (row_lands l pa hu j)
    have b := restore hy (v j) (K j) v hv (row_lands r pb hv j)
    exact joint_frame _ _ _ _
      (transport X X _ (l.tp j) _ _ _ _ (w j) (w j) u u w w 1 a a
        (by rw [hw,hu,one_mul]) (fun k => by rw [hw,hu,one_mul]))
      (transport Y Y _ (l.tp j) _ _ _ _ (z j) (z j) v v z z 1 b b
        (by rw [hz,hv,one_mul]) (fun k => by rw [hz,hv,one_mul]))
      (transport X Y _ (l.tp j) _ _ _ _ (w j) (z j) u v w z c a b (s j) s)
      (j,r₀,false,o)
  choose L ht ha hb using produce
  exact ⟨fun j => take (L j),replace_row l hx hu tx tu w hw L ht ha,
    replace_row r hy hv ty tv z hz L ht hb⟩

end FlagPowers
