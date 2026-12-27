import NobBalLocal
import NobDegExpand

namespace NonorthogonalBalancing
open Matrix Finset QuantumCommon BlockDiagMemory QCert DirectionalCalibration SymmetricCondition CentralTargetRates CongruentForms
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker

variable {D T I B E F S : Type} [Fintype D] [DecidableEq D] [Nonempty D] [Fintype B]
    [DecidableEq B] [Nonempty B] [Fintype T] [Nonempty T] [Fintype E] [DecidableEq E]
    [Fintype F] [DecidableEq F] [Fintype S] [DecidableEq S] {m g : ℕ}

theorem bal_physical
    (tag : T → I) (P : I → Sq D) (Z : I → Sq ((Fin m → D) × B))
    (W : T → CPTPMap ((Fin m → D) × B) (Fin m → D))
    (hw : ∀ a, krausDegree g (W a).toCPMap)
    (hs : ∀ a k i, i ≠ tag a → Tens m (P i) * (W a).kraus k * Z i = (W a).kraus k * Z i)
    (U : T → Matrix F E ℂ) (H : Sq E) (A : I → Sq E) (Q : I → Sq S)
    {θ η : ℝ} (hθ : 0 ≤ θ) (ht : θ ≤ 1/2)
    (hl : (1-θ) • (1:Sq E) ≤ ∑ a, (U a)ᴴ * U a)
    (hu : ∑ a, (U a)ᴴ * U a ≤ 1) (hd : ‖H-1‖ ≤ η) (hd' : Hᴴ = H)
    (ha : ∀ i, U i * A (tag i) = 0)
    {C : SlotSets m (2*g) → Type} [∀ j, Fintype (C j)]
    (R : ∀ j, C j → (j.val → D) → Matrix (Fin m → D) ((Fin m → D) × S) ℂ)
    (hr : ∀ j, ∑ c, ∑ u, (R j c u)ᴴ * R j c u = 1)
    (hb : ∀ j (M : Sq (j.val → D)), (∑ c, ∑ u, ∑ v, M u v • ((R j c u)ᴴ * R j c v)) =
        slotEmbed j.val M ⊗ₖ (1:Sq S))
    (hdg : ∀ j c u, slotDegree (2*g) (R j c u))
    (hfix : ∀ j c u i, Tens m (P i) * R j c u * (Tens m (P i) ⊗ₖ Q i) =
        R j c u * (Tens m (P i) ⊗ₖ Q i))
    (hc : 2*(η+θ)*(Fintype.card T:ℝ)*Fintype.card B * slotCount m g (Fintype.card D) *
      (maskCount m g:ℝ)^2 * (Fintype.card D:ℝ)^(2*g) ≤ 1/2) :
    ∃ M : CPMap (E × ((Fin m → D) × B) × S) (Fin m → D),
      M.krausSum = H ⊗ₖ (1:Sq (((Fin m → D) × B) × S)) ∧
      (∀ k, slotDegree (3*g) ((M.kraus k).submatrix id (balOrd _ _ _ _))) ∧
      ∀ k i, Tens m (P i) * M.kraus k * (A i ⊗ₖ (Z i ⊗ₖ Q i)) =
        M.kraus k * (A i ⊗ₖ (Z i ⊗ₖ Q i)) := by
  obtain ⟨V,hv,hdeg,hlegal⟩ := bal_rank_bound tag P Z W hw hs
  let K := Fin (Fintype.card B * slotCount m g (Fintype.card D))
  let inst : Nonempty K := Fin.pos_iff_nonempty.mp
    (Nat.mul_pos Fintype.card_pos (bal_slot_pos m g _))
  have hn (a : T) (k : K) (b : T) (l : K) : ‖V a k * (V b l)ᴴ‖ ≤ 1 := by
    apply (l2_opNorm_mul _ _).trans
    rw [l2_opNorm_conjTranspose]
    exact (mul_le_mul (bal_col_norm _ (hv a) k) (bal_col_norm _ (hv b) l)
      (norm_nonneg _) zero_le_one).trans (one_mul _).le
  choose N hN hg using fun a k b l => local_expansion
    (slotDegree_mul (hdeg a k) (hdeg b l)) (hn a k b l)
  refine bal_local tag P Z V hv hdeg hlegal U H A Q hθ ht hl hu hd hd' ha R hr hb hdg hfix
    N hN hg ?_
  rw [Fintype.card_fin,Nat.cast_mul]
  have he : 0 ≤ η := (norm_nonneg _).trans hd
  have hm : (1:ℝ) ≤ maskCount m g := by exact_mod_cast bal_mask_pos m g
  have hf : (maskCount m g:ℝ) ≤ (maskCount m g:ℝ)^2 := by nlinarith
  calc
    _ ≤ 2*(θ+η)*Fintype.card T * ((Fintype.card B:ℝ)*slotCount m g (Fintype.card D)) *
      (maskCount m g:ℝ)^2 * (Fintype.card D:ℝ)^(2*g) := by gcongr
    _ ≤ 1 := by linarith

end NonorthogonalBalancing
