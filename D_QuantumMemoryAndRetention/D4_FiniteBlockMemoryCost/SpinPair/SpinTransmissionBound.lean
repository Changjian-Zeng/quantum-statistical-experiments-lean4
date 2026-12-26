import SpinTransmission

noncomputable section
namespace SpinGrouped
open Module Matrix ContinuousLinearMap BlockDiagMemory QuantumCommon PairedTransfer PairedDelivery
open scoped InnerProductSpace ComplexOrder MatrixOrder
set_option maxHeartbeats 1250000

variable {I J : Type} [Fintype I] [Fintype J] {n m : ℕ}
  {p q c s c₀ ε d δ N : ℝ}
  {u : I ↪ spinSpace n} {v : J ↪ spinSpace n} {a : I → spinSpace m} {b : J → spinSpace m}
  {P R : I → J → ℂ} {r z t : ℝ} {k : ℕ}

def Admissible (p δ z : ℝ) (u : I ↪ spinSpace n) (a : I → spinSpace m) (l : I → ℝ) : Prop :=
  Keeps p δ u ∧ ∃ α ≥ 0, z + Fintype.card I * α ≤ 1-δ ∧
    ∀ i, weight p (u i) * l i ≤ α * weight p (a i)

theorem Admissible.bound (h : Admissible p δ z u a (fun i => ∑ j, ‖R i j‖))
    (hp : 0 < p) (hp' : p < 1/2) (hδ : 0 ≤ δ)
    {A : Spin m} (hA : Aᴴ * A = 1) :
    (z:ℂ) • operator (spinSpace m) (density p A) +
      extra (vector A ∘ a) (weight p ∘ u) (fun i => ∑ j, ‖R i j‖) ≤
    ((∑ i, (weight p ∘ u) i : ℝ) : ℂ) • operator (spinSpace m) (density p A) := by
  obtain ⟨ret,α,hα,sz,le⟩ := h
  apply combined_le hp hp' hA a hα le
  have := cutoff_mass hδ ret
  simp only [Function.comp_apply] at this
  linarith

def allocation (p z : ℝ) (A : Spin m) := (z:ℂ) • operator (spinSpace m) (density p A)

theorem transmission
    (hp : 0 < p) (hp' : p < 1/2) (hq : 0 < q) (hq' : q < 1/2)
    (hu : c^2+s^2=1) (hδ : 0 ≤ δ)
    (near : Realizes (weight p ∘ u) (weight q ∘ v) P k r
      (allocation p z (1 : Spin m)) (allocation q t (spinTurn c s m)))
    (cr : ∀ i j, spinTurn c s n (u i) (v j) = P i j + R i j * spinTurn c s m (a i) (b j))
    (rows : ∀ i, ∑ j, ‖R i j‖ ≤ 1-r) (cols : ∀ j, ∑ i, ‖R i j‖ ≤ 1-r)
    (left : Admissible p δ z u a (fun i => ∑ j, ‖R i j‖))
    (right : Admissible q δ t v b (fun j => ∑ i, ‖R i j‖)) :
    spinTask (max 2 k) (fun i => blockDiagonal' (spinPairRows p q c s n i))
      (fun i => blockDiagonal' (spinPairRows p q c s m i)) (fun _ => δ) := by
  have e (l : ℕ) : (1 : Spin l)ᴴ * 1 = 1 := by simp
  have f (l : ℕ) := spin_turn_unit l hu
  have cross (i : I) (j : J) :
      ⟪(vector (1 : Spin n) ∘ u) i,(vector (spinTurn c s n) ∘ v) j⟫_ℂ =
      P i j + R i j * ⟪(vector (1 : Spin m) ∘ a) i,(vector (spinTurn c s m) ∘ b) j⟫_ℂ := by
    simpa only [Function.comp_apply,vector_inner,conjTranspose_one,Matrix.one_mul] using cr i j
  obtain ⟨Φ,rk,x,y⟩ := common_channel
    ((vector_orthonormal (e n)).comp u u.injective) ((vector_orthonormal (f n)).comp v v.injective)
    near (fun i => (vector_orthonormal (e m)).norm_eq_one (a i))
    (fun j => (vector_orthonormal (f m)).norm_eq_one (b j)) cross rows cols
    (fun i => (weight_pos hp hp' (u i)).le) (fun j => (weight_pos hq hq' (v j)).le)
    (density_state hp hp' (e m)) (density_state hq hq' (f m))
    (left.bound hp hp' hδ (e m)) (Admissible.bound (R := fun j i => R i j) right hq hq' hδ (f m))
    (retained_le hp hp' u _) (retained_le hq hq' v _)
    (density_state hp hp' (e n)) (density_state hq hq' (f n))
    (cutoff_mass hδ left.1) (cutoff_mass hδ right.1)
  refine ⟨Φ,rk,?_⟩
  rintro (_|_)
  · change spinNear (Φ.apply (blockDiagonal' (spinFirst p n))) (blockDiagonal' (spinFirst p m)) δ
    rw [← spin_first_blocks,← spin_first_blocks]
    simpa only [density,conjTranspose_one,Matrix.one_mul,Matrix.mul_one] using x
  · change spinNear (Φ.apply (blockDiagonal' (spinRow q c s n))) (blockDiagonal' (spinRow q c s m)) δ
    rw [← spin_second_blocks,← spin_second_blocks]
    exact y

theorem physical_bound
    {X Y : Matrix (Fin 2) (Fin 2) ℂ} (hx : IsQuantumState X) (hy : IsQuantumState Y)
    (basis : ∀ l, spinPairExact X Y p q c s l)
    (hp : 0 < p) (hp' : p < 1/2) (hq : 0 < q) (hq' : q < 1/2)
    (hu : c^2+s^2=1) (hδ : 0 ≤ δ)
    (hc : 0 < c₀) (he : 0 < ε) (hn : 1 ≤ N) (hd : 0 < d)
    (near : Realizes (weight p ∘ u) (weight q ∘ v) P (width c₀ ε N d) r
      (allocation p z (1 : Spin m)) (allocation q t (spinTurn c s m)))
    (cr : ∀ i j, spinTurn c s n (u i) (v j) = P i j + R i j * spinTurn c s m (a i) (b j))
    (rows : ∀ i, ∑ j, ‖R i j‖ ≤ 1-r) (cols : ∀ j, ∑ i, ‖R i j‖ ≤ 1-r)
    (left : Admissible p δ z u a (fun i => ∑ j, ‖R i j‖))
    (right : Admissible q δ t v b (fun j => ∑ i, ‖R i j‖)) :
    ∃ K : ℕ, (K:ℝ) ≤ (8+64/(c₀^2*ε))*(1+N/d^3) ∧ spinOriginal X Y hx hy n m K (fun _ => δ) := by
  refine ⟨_,width_bound hc he hn hd,?_⟩
  rw [spin_original_iff,spin_pair_task basis]
  exact transmission hp hp' hq hq' hu hδ near cr rows cols left right

end SpinGrouped
