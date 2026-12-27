import NobBalPhysical
import NobReset

namespace NonorthogonalBalancing
open Matrix Finset QuantumCommon BlockDiagMemory QCert DirectionalCalibration SymmetricCondition CentralTargetRates CongruentForms
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker

variable {D T I B E F : Type} [Fintype D] [DecidableEq D] [Nonempty D] [Fintype B]
    [DecidableEq B] [Nonempty B] [Fintype T] [Nonempty T] [Fintype E] [DecidableEq E]
    [Fintype F] [DecidableEq F] {m g : ℕ}

theorem balance_tag_shared
    (tag : T → I) (P : I → Sq D) (Z : I → Sq ((Fin m → D) × B))
    (W : T → CPTPMap ((Fin m → D) × B) (Fin m → D))
    (hw : ∀ a, krausDegree g (W a).toCPMap)
    (hs : ∀ a k i, i ≠ tag a → Tens m (P i) * (W a).kraus k * Z i = (W a).kraus k * Z i)
    (U : T → Matrix F E ℂ) (H : Sq E) (A : I → Sq E)
    {θ η : ℝ} (hθ : 0 ≤ θ) (ht : θ ≤ 1/2)
    (hl : (1-θ) • (1:Sq E) ≤ ∑ a, (U a)ᴴ * U a)
    (hu : ∑ a, (U a)ᴴ * U a ≤ 1) (hd : ‖H-1‖ ≤ η) (hd' : Hᴴ = H)
    (ha : ∀ i, U i * A (tag i) = 0)
    (hp : ∀ i, P i * P i = P i) (x : D → ℂ)
    (hx : star x ⬝ᵥ x = 1) (h : ∀ i, P i *ᵥ x = x)
    (hc : 2*(η+θ)*(Fintype.card T:ℝ)*Fintype.card B * slotCount m g (Fintype.card D) *
      (maskCount m g:ℝ)^2 * (Fintype.card D:ℝ)^(2*g) ≤ 1/2) :
    ∃ M : CPMap (E × ((Fin m → D) × B) × Unit) (Fin m → D),
      M.krausSum = H ⊗ₖ (1:Sq (((Fin m → D) × B) × Unit)) ∧
      (∀ k, slotDegree (3*g) ((M.kraus k).submatrix id (balOrd _ _ _ _))) ∧
      ∀ k i, Tens m (P i) * M.kraus k * (A i ⊗ₖ (Z i ⊗ₖ (1:Sq Unit))) =
        M.kraus k * (A i ⊗ₖ (Z i ⊗ₖ (1:Sq Unit))) := by
  obtain ⟨C,inst,R,hr,hb,hdg,hfix⟩ := reset_shared m g P hp x hx h
  exact bal_physical tag P Z W hw hs U H A (fun _ => (1:Sq Unit)) hθ ht hl hu hd hd' ha
    R hr hb hdg hfix hc

theorem balance_tag_supplied
    (tag : T → I) (P : I → Sq D) (Z : I → Sq ((Fin m → D) × B))
    (W : T → CPTPMap ((Fin m → D) × B) (Fin m → D))
    (hw : ∀ a, krausDegree g (W a).toCPMap)
    (hs : ∀ a k i, i ≠ tag a → Tens m (P i) * (W a).kraus k * Z i = (W a).kraus k * Z i)
    (U : T → Matrix F E ℂ) (H : Sq E) (A : I → Sq E)
    {θ η : ℝ} (hθ : 0 ≤ θ) (ht : θ ≤ 1/2)
    (hl : (1-θ) • (1:Sq E) ≤ ∑ a, (U a)ᴴ * U a)
    (hu : ∑ a, (U a)ᴴ * U a ≤ 1) (hd : ‖H-1‖ ≤ η) (hd' : Hᴴ = H)
    (ha : ∀ i, U i * A (tag i) = 0)
    (hp : ∀ i, P i * P i = P i)
    (Q : I → Sq (Fin (2*g) → D)) (hq : ∀ i, Tens (2*g) (P i) * Q i = Q i)
    (hc : 2*(η+θ)*(Fintype.card T:ℝ)*Fintype.card B * slotCount m g (Fintype.card D) *
      (maskCount m g:ℝ)^2 * (Fintype.card D:ℝ)^(2*g) ≤ 1/2) :
    ∃ M : CPMap (E × ((Fin m → D) × B) × (Fin (2*g) → D)) (Fin m → D),
      M.krausSum = H ⊗ₖ (1:Sq (((Fin m → D) × B) × (Fin (2*g) → D))) ∧
      (∀ k, slotDegree (3*g) ((M.kraus k).submatrix id (balOrd _ _ _ _))) ∧
      ∀ k i, Tens m (P i) * M.kraus k * (A i ⊗ₖ (Z i ⊗ₖ Q i)) =
        M.kraus k * (A i ⊗ₖ (Z i ⊗ₖ Q i)) := by
  obtain ⟨C,inst,R,hr,hb,hdg,hfix⟩ := reset_supplied m g P hp Q hq
  exact bal_physical tag P Z W hw hs U H A Q hθ ht hl hu hd hd' ha
    R hr hb hdg hfix hc

theorem balance_shared
    (P : T → Sq D) (Z : T → Sq ((Fin m → D) × B))
    (W : T → CPTPMap ((Fin m → D) × B) (Fin m → D))
    (hw : ∀ a, krausDegree g (W a).toCPMap)
    (hs : ∀ a k i, i ≠ a → Tens m (P i) * (W a).kraus k * Z i = (W a).kraus k * Z i)
    (U : T → Matrix F E ℂ) (H : Sq E) (A : T → Sq E)
    {θ η : ℝ} (hθ : 0 ≤ θ) (ht : θ ≤ 1/2)
    (hl : (1-θ) • (1:Sq E) ≤ ∑ a, (U a)ᴴ * U a)
    (hu : ∑ a, (U a)ᴴ * U a ≤ 1) (hd : ‖H-1‖ ≤ η) (hd' : Hᴴ = H)
    (ha : ∀ i, U i * A i = 0)
    (hp : ∀ i, P i * P i = P i) (x : D → ℂ)
    (hx : star x ⬝ᵥ x = 1) (h : ∀ i, P i *ᵥ x = x)
    (hc : 2*(η+θ)*(Fintype.card T:ℝ)*Fintype.card B * slotCount m g (Fintype.card D) *
      (maskCount m g:ℝ)^2 * (Fintype.card D:ℝ)^(2*g) ≤ 1/2) :
    ∃ M : CPMap (E × ((Fin m → D) × B) × Unit) (Fin m → D),
      M.krausSum = H ⊗ₖ (1:Sq (((Fin m → D) × B) × Unit)) ∧
      (∀ k, slotDegree (3*g) ((M.kraus k).submatrix id (balOrd _ _ _ _))) ∧
      ∀ k i, Tens m (P i) * M.kraus k * (A i ⊗ₖ (Z i ⊗ₖ (1:Sq Unit))) =
        M.kraus k * (A i ⊗ₖ (Z i ⊗ₖ (1:Sq Unit))) := by
  exact balance_tag_shared id P Z W hw hs U H A hθ ht hl hu hd hd' ha hp x hx h hc

theorem balance_shared_channel
    (P : T → Sq D) (Z : T → Sq ((Fin m → D) × B))
    (W : T → CPTPMap ((Fin m → D) × B) (Fin m → D))
    (hw : ∀ a, krausDegree g (W a).toCPMap)
    (hs : ∀ a k i, i ≠ a → Tens m (P i) * (W a).kraus k * Z i = (W a).kraus k * Z i)
    (U : T → Matrix F E ℂ) (A : T → Sq E)
    {θ : ℝ} (hθ : 0 ≤ θ) (ht : θ ≤ 1/2)
    (hl : (1-θ) • (1:Sq E) ≤ ∑ a, (U a)ᴴ * U a)
    (hu : ∑ a, (U a)ᴴ * U a ≤ 1)
    (ha : ∀ i, U i * A i = 0)
    (hp : ∀ i, P i * P i = P i) (x : D → ℂ)
    (hx : star x ⬝ᵥ x = 1) (h : ∀ i, P i *ᵥ x = x)
    (hc : 2*θ*(Fintype.card T:ℝ)*Fintype.card B * slotCount m g (Fintype.card D) *
      (maskCount m g:ℝ)^2 * (Fintype.card D:ℝ)^(2*g) ≤ 1/2) :
    ∃ M : CPTPMap (E × ((Fin m → D) × B) × Unit) (Fin m → D),
      (∀ k, slotDegree (3*g) ((M.kraus k).submatrix id (balOrd _ _ _ _))) ∧
      ∀ k i, Tens m (P i) * M.kraus k * (A i ⊗ₖ (Z i ⊗ₖ (1:Sq Unit))) =
        M.kraus k * (A i ⊗ₖ (Z i ⊗ₖ (1:Sq Unit))) := by
  have hc' : 2*(0+θ)*(Fintype.card T:ℝ)*Fintype.card B * slotCount m g (Fintype.card D) *
      (maskCount m g:ℝ)^2 * (Fintype.card D:ℝ)^(2*g) ≤ 1/2 := by simpa only [zero_add] using hc
  obtain ⟨M,hm,hg,hs'⟩ := balance_shared P Z W hw hs U 1 A hθ ht hl hu
    (by simp) (by simp) ha hp x hx h hc'
  rw [one_kronecker_one] at hm
  exact ⟨⟨M,hm⟩,hg,hs'⟩

theorem balance_supplied
    (P : T → Sq D) (Z : T → Sq ((Fin m → D) × B))
    (W : T → CPTPMap ((Fin m → D) × B) (Fin m → D))
    (hw : ∀ a, krausDegree g (W a).toCPMap)
    (hs : ∀ a k i, i ≠ a → Tens m (P i) * (W a).kraus k * Z i = (W a).kraus k * Z i)
    (U : T → Matrix F E ℂ) (H : Sq E) (A : T → Sq E)
    {θ η : ℝ} (hθ : 0 ≤ θ) (ht : θ ≤ 1/2)
    (hl : (1-θ) • (1:Sq E) ≤ ∑ a, (U a)ᴴ * U a)
    (hu : ∑ a, (U a)ᴴ * U a ≤ 1) (hd : ‖H-1‖ ≤ η) (hd' : Hᴴ = H)
    (ha : ∀ i, U i * A i = 0)
    (hp : ∀ i, P i * P i = P i)
    (Q : T → Sq (Fin (2*g) → D)) (hq : ∀ i, Tens (2*g) (P i) * Q i = Q i)
    (hc : 2*(η+θ)*(Fintype.card T:ℝ)*Fintype.card B * slotCount m g (Fintype.card D) *
      (maskCount m g:ℝ)^2 * (Fintype.card D:ℝ)^(2*g) ≤ 1/2) :
    ∃ M : CPMap (E × ((Fin m → D) × B) × (Fin (2*g) → D)) (Fin m → D),
      M.krausSum = H ⊗ₖ (1:Sq (((Fin m → D) × B) × (Fin (2*g) → D))) ∧
      (∀ k, slotDegree (3*g) ((M.kraus k).submatrix id (balOrd _ _ _ _))) ∧
      ∀ k i, Tens m (P i) * M.kraus k * (A i ⊗ₖ (Z i ⊗ₖ Q i)) =
        M.kraus k * (A i ⊗ₖ (Z i ⊗ₖ Q i)) := by
  exact balance_tag_supplied id P Z W hw hs U H A hθ ht hl hu hd hd' ha hp Q hq hc

theorem balance_supplied_channel
    (P : T → Sq D) (Z : T → Sq ((Fin m → D) × B))
    (W : T → CPTPMap ((Fin m → D) × B) (Fin m → D))
    (hw : ∀ a, krausDegree g (W a).toCPMap)
    (hs : ∀ a k i, i ≠ a → Tens m (P i) * (W a).kraus k * Z i = (W a).kraus k * Z i)
    (U : T → Matrix F E ℂ) (A : T → Sq E)
    {θ : ℝ} (hθ : 0 ≤ θ) (ht : θ ≤ 1/2)
    (hl : (1-θ) • (1:Sq E) ≤ ∑ a, (U a)ᴴ * U a)
    (hu : ∑ a, (U a)ᴴ * U a ≤ 1)
    (ha : ∀ i, U i * A i = 0)
    (hp : ∀ i, P i * P i = P i)
    (Q : T → Sq (Fin (2*g) → D)) (hq : ∀ i, Tens (2*g) (P i) * Q i = Q i)
    (hc : 2*θ*(Fintype.card T:ℝ)*Fintype.card B * slotCount m g (Fintype.card D) *
      (maskCount m g:ℝ)^2 * (Fintype.card D:ℝ)^(2*g) ≤ 1/2) :
    ∃ M : CPTPMap (E × ((Fin m → D) × B) × (Fin (2*g) → D)) (Fin m → D),
      (∀ k, slotDegree (3*g) ((M.kraus k).submatrix id (balOrd _ _ _ _))) ∧
      ∀ k i, Tens m (P i) * M.kraus k * (A i ⊗ₖ (Z i ⊗ₖ Q i)) =
        M.kraus k * (A i ⊗ₖ (Z i ⊗ₖ Q i)) := by
  have hc' : 2*(0+θ)*(Fintype.card T:ℝ)*Fintype.card B * slotCount m g (Fintype.card D) *
      (maskCount m g:ℝ)^2 * (Fintype.card D:ℝ)^(2*g) ≤ 1/2 := by simpa only [zero_add] using hc
  obtain ⟨M,hm,hg,hs'⟩ := balance_supplied P Z W hw hs U 1 A hθ ht hl hu
    (by simp) (by simp) ha hp Q hq hc'
  rw [one_kronecker_one] at hm
  exact ⟨⟨M,hm⟩,hg,hs'⟩

end NonorthogonalBalancing
