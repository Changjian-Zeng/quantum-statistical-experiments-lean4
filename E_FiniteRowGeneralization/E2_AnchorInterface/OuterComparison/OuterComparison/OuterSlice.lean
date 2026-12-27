import OuterComparison.OuterRegister

/-! Fixing the auxiliary input selects a channel that is exact on all
rows with that input and respects the support of every covering row. -/
namespace QuantumCommon
open Matrix QCert BlockDiagMemory
open scoped Kronecker ComplexOrder

variable {I J H τ : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    [Fintype H] [DecidableEq H] {X : τ → Sq I} {Y : τ → Sq J} {K : τ → Sq H}

theorem outer_slice_prepare (X : τ → Sq I) {A : Sq H} (ha : IsQuantumState A) :
    Exact X (fun j => X j ⊗ₖ A) := by
  obtain ⟨R,hR⟩ := constant_state_channel Unit A ha
  have prep : Exact (fun _ : τ => (1 : Sq Unit)) (fun _ => A) :=
    ⟨R,fun _ => by rw [hR]; simp⟩
  refine exact_trans ?_ (exact_kron (exact_id X) prep)
  let e : I × Unit ≃ I := Equiv.prodUnique I Unit
  obtain ⟨U,hU⟩ := (common_relabel_iff (Equiv.refl I) e X X).mp (exact_id X)
  refine ⟨U,fun j => ?_⟩
  have h : U.apply (X j) = (X j).submatrix e e := hU j
  rw [h]
  ext ⟨a,⟨⟩⟩ ⟨b,⟨⟩⟩ : 1
  simp [e,kroneckerMap_apply]

theorem outer_slice_equal (hx : ∀ i, IsQuantumState (X i)) (_hy : ∀ i, IsQuantumState (Y i))
    (hk : ∀ i, IsQuantumState (K i))
    (h : Exact (fun i => X i ⊗ₖ K i) (fun i => Y i ⊗ₖ K i)) (i : τ) :
    ∃ T : CPTPMap I J, (∀ j, supportedIn (K i) (K j) → supportedIn (T.apply (X j)) (Y j)) ∧
      ∀ j, K i = K j → T.apply (X j) = Y j := by
  obtain ⟨Φ,hΦ⟩ := exact_trans h (exact_drop Y K (fun j => (hk j).2))
  obtain ⟨R,hR⟩ := outer_slice_prepare X (hk i)
  refine ⟨Φ.comp R,?_,?_⟩
  · intro j hsub
    rw [CPTPMap.comp_apply,hR,← hΦ j]
    have self : supportedIn (X j) (X j) := domain_of_le (by rw [sub_self]; exact PosSemidef.zero)
    let S : PositiveTP (I × H) J :=
      ⟨Φ.toLinearMap,fun _ hpos => Φ.apply_posSemidef hpos,Φ.apply_trace⟩
    exact domain_map S (domain_tensor (hx j).1 (hk j).1 self hsub)
  · intro j he
    rw [CPTPMap.comp_apply,hR,he,hΦ]

theorem outer_slice (hx : ∀ i, IsQuantumState (X i)) (hy : ∀ i, IsQuantumState (Y i))
    (hk : ∀ i, IsQuantumState (K i))
    (h : Exact (fun i => X i ⊗ₖ K i) (fun i => Y i ⊗ₖ K i)) (i : τ) :
    ∃ T : CPTPMap I J, (∀ j, supportedIn (K i) (K j) → supportedIn (T.apply (X j)) (Y j)) ∧
      T.apply (X i) = Y i := by
  obtain ⟨T,hs,e⟩ := outer_slice_equal hx hy hk h i
  exact ⟨T,hs,e i rfl⟩

end QuantumCommon
