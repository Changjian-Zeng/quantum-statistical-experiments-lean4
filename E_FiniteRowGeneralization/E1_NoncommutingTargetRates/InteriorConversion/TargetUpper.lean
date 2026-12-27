import SourceRates

/-! An upper bound on exact slopes at a faithful target controls slopes of
nearby targets, even when the witnessing block lengths vary. -/
namespace QuantumCommon
open Matrix QCert BlockDiagMemory Filter Topology
open scoped Kronecker

variable {ι I J : Type} [Fintype ι] [Nonempty ι] [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J] [Nonempty J] {X : ι → Sq I} {Y : ι → Sq J}

/-- Choose the correction length before selecting the nearby target and
its successful block. Each group of k outputs uses c extra source copies. -/
private theorem slope_upper_injective {α : Type} {l : Filter α} [l.NeBot]
    {Z : α → ι → Sq J} (hx : ∀ i, IsQuantumState (X i)) (hi : Function.Injective X)
    (hy : ∀ i, IsFaithfulState (Y i)) {r : ℝ} (hr : 0 ≤ r)
    (hc : ∀ i, Tendsto (fun x => Z x i) l (𝓝 (Y i)))
    (hs : ∀ᶠ x in l, (∀ i, IsQuantumState (Z x i)) ∧
      ∃ z ∈ blockSlopes (plainBlocks X (Z x)), r < z) :
    ∀ u ∈ upperBounds (blockSlopes (plainBlocks X Y)), r ≤ u := by
  obtain ⟨c,f⟩ := fixed_extra hx hi hy (hs.mono fun _ v => v.1) hc
  intro u hu
  have pu : 0 ≤ u := hu ⟨1,0,one_pos,exact_empty X Y (fun i => (hx i).2) 1,by simp⟩
  by_contra! lt
  obtain ⟨k,hk⟩ := exists_nat_gt (max 0 (r*u*c/(r-u)))
  obtain ⟨pk,gk⟩ := max_lt_iff.mp hk
  have gap := (div_lt_iff₀ (sub_pos.mpr lt)).mp gk
  obtain ⟨x,fix,hz,_,⟨n,m,hn,g,rfl⟩,v⟩ := ((f k).and hs).exists
  have st := plain_stable X (Z x) (fun i => (hx i).2) (fun i => (hz i).2)
  have block : plainBlocks X Y (n*k+m*c) (m*k) :=
    exact_trans (keep_suffix (c := m*c) (repeat_block st g k)) (repair_many fix m)
  have pos : 0 < n*k+m*c := Nat.add_pos_left (Nat.mul_pos hn (by exact_mod_cast pk)) _
  have q := (div_le_iff₀ (Nat.cast_pos.mpr pos : (0:ℝ) < _)).mp
    (hu ⟨_,_,pos,block,rfl⟩)
  push_cast at q
  have hn' : (0:ℝ) < n := Nat.cast_pos.mpr hn
  have t := (lt_div_iff₀ hn').mp v
  have pm := (mul_nonneg hr hn'.le).trans_lt t
  linarith only [mul_lt_mul_of_pos_left gap pm,
    mul_le_mul_of_nonneg_right t.le (mul_nonneg pu pk.le),mul_le_mul_of_nonneg_left q hr]

/-- Equal source rows force equal positive-output rows throughout the
approximating family. The limit therefore descends to distinct inputs. -/
theorem near_slope_upper (hx : ∀ i, IsQuantumState (X i))
    (hy : ∀ i, IsFaithfulState (Y i)) {r : ℝ} (hr : 0 ≤ r)
    (h : ∃ᶠ Z in 𝓝 Y, (∀ i, IsQuantumState (Z i)) ∧
      ∃ z ∈ blockSlopes (plainBlocks X Z), r < z) :
    ∀ u ∈ upperBounds (blockSlopes (plainBlocks X Y)), r ≤ u := by
  classical
  let S : Set (ι → Sq J) := {Z | (∀ i, IsQuantumState (Z i)) ∧
    ∃ z ∈ blockSlopes (plainBlocks X Z), r < z}
  have : (𝓝[S] Y).NeBot := frequently_iff_neBot.mp h
  have hs : ∀ᶠ Z in 𝓝[S] Y, Z ∈ S := self_mem_nhdsWithin
  have hc (i : ι) : Tendsto (fun Z : ι → Sq J => Z i) (𝓝[S] Y) (𝓝 (Y i)) :=
    (continuous_apply i).continuousWithinAt.tendsto
  have eq (i j : ι) (e : X i = X j) : Y i = Y j := by
    have v : (fun Z : ι → Sq J => Z i) =ᶠ[𝓝[S] Y] (fun Z => Z j) := by
      filter_upwards [hs] with Z hz
      obtain ⟨p,_,⟨n,m,hn,g,rfl⟩,t⟩ := hz
      have hm : 0 < m := by
        have v := (lt_div_iff₀ (Nat.cast_pos.mpr hn : (0:ℝ) < n)).mp t
        exact Nat.cast_pos.mp ((mul_nonneg hr (Nat.cast_nonneg n)).trans_lt v)
      exact plain_identical hx p hm g e
    exact tendsto_nhds_unique ((hc i).congr' v) (hc j)
  let e : Set.range X → ι := fun t => Classical.choose t.property
  have he (t : Set.range X) : X (e t) = t.val := Classical.choose_spec t.property
  have hi : Function.Injective (fun t => X (e t)) := by
    intro a b v
    exact Subtype.ext ((he a).symm.trans (v.trans (he b)))
  have restricted : ∀ᶠ Z in 𝓝[S] Y, (∀ t, IsQuantumState (Z (e t))) ∧
      ∃ z ∈ blockSlopes (plainBlocks (fun t => X (e t)) (fun t => Z (e t))), r < z := by
    filter_upwards [hs] with Z hz
    obtain ⟨p,z,⟨n,m,hn,⟨Φ,f⟩,q⟩,v⟩ := hz
    exact ⟨fun t => p (e t),z,⟨n,m,hn,⟨Φ,fun t => f (e t)⟩,q⟩,v⟩
  have upper := slope_upper_injective (Z := fun (Z : ι → Sq J) t => Z (e t))
    (fun t => hx (e t)) hi (fun t => hy (e t)) hr (fun t => hc (e t)) restricted
  intro u hu
  apply upper u
  rintro z ⟨n,m,hn,⟨Φ,f⟩,q⟩
  refine hu ⟨n,m,hn,⟨Φ,?_⟩,q⟩
  intro i
  let t : Set.range X := ⟨X i,i,rfl⟩
  have a : X (e t) = X i := he t
  have v : Φ.apply (tensorPowerMat (X (e t)) n) = tensorPowerMat (Y (e t)) m := f t
  rwa [eq _ _ a,a] at v

end QuantumCommon
