import SignedFiveDyadicRate
/-! The midpoint grid augmented by the one reciprocal spacing per reference count. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.Shell.LocalPhase
open Torus Torus.Rigid Cyclic Stencil Replicas
open Torus.Bridge.Chart Torus.Vacuum Torus.Vacuum.Comparison
open Unpaired LinkRP
variable {N : Shape} {β : ℝ} {k : ℤ} {L : Period}
variable {r m : ℕ} {F G : Field N → ℂ}


open Torus.Bridge
variable {q : Mesh 1} {n d h j : ℕ} {b c t u v D B K : ℝ}
variable {s : Set ℝ} {f g : ℝ → ℂ}

variable {ε w : ℝ} {X : Samples n}

variable {ι : Type} {G₁ : Filter ι} {Q : ι → Mesh 1} {u₁ : ι → ℝ}

open MarkFlow
variable {o : ℕ+} {θ φ τ : ℝ} {z : ℂ}

variable {δ : ℝ} {P : Mesh 1 → Prop} {Y₁ : ι → ℝ → ℂ}

variable {G₂ : Filter ι} {H : ι → ι} {T U : ι → ℂ}

variable {R R₁ : Selection}

variable {A : ℕ → Mesh 1} {D₀ : ℕ → ℝ}

def CenteredNet (δ : ℝ) (q : Mesh 1) := IsMidpoint δ q ∨ ExactCount q

lemma center_net (δ : ℝ) : CellNet δ (CenteredNet δ) := by
  intro q x a y
  obtain ⟨b,e,u₀,v₁⟩ := midpoint_net δ q x a y
  exact ⟨b,e,u₀,Or.inl v₁⟩

def anchorFilter (P : Mesh 1 → Prop) (o : ℕ+) (θ : ℝ) (L : Period) :=
  netFilter P (aligned o θ L) id

def markFilter (P : Mesh 1 → Prop) (o : ℕ+) (θ : ℝ) (X : Samples n) :=
  netFilter P (strideNode (blockPower o.val θ) univ X) Observation.grid

lemma first_to_mesh (P : Mesh 1 → Prop) (o : ℕ+) (θ : ℝ) (L : Period) :
    Tendsto id (anchorFilter P o θ L) (approach thermalNode L) :=
  tendsto_id.mono_left ((net_le _ _ _).trans inf_le_left)

lemma word_to_mesh (P : Mesh 1 → Prop) (o : ℕ+) (θ : ℝ) (X : Samples n) :
    Tendsto Observation.grid (markFilter P o θ X) (approach thermalNode X.1) :=
  (grid_tends X).mono_left ((net_le _ _ _).trans (stride_le _ _ _))

lemma rung_anchor (y : ∀ q, ExactCount q → P q) (m₀ : 1 < o.val)
    (a : 0 ≤ θ) (v : θ < 1) (l : L ∈ sizes) :
    Tendsto (rungGrid o θ L) atTop (anchorFilter P o θ L) :=
  tendsto_inf.mpr ⟨(tendsto_inf.mp (rung_first m₀ a v l)).1,
    tendsto_principal.mpr (.of_forall fun d => y _ (rung_exact o θ L d))⟩

lemma rung_sample (y : ∀ q, ExactCount q → P q) (m₀ : 1 < o.val)
    (a : 0 ≤ θ) (v : θ < 1) (l : X.1 ∈ sizes) :
    Tendsto (rungObs o θ X) atTop (markFilter P o θ X) :=
  tendsto_inf.mpr ⟨(tendsto_inf.mp (rung_words (X:=X) m₀ a v l)).1,
    tendsto_principal.mpr (.of_forall fun d => y _ (rung_exact o θ X.1 d))⟩

end YMCS.Marked.Shell.LocalPhase
end
