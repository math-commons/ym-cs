import SignedFiveSampleSelection
/-! The discretized target uses precisely the accepted histories with the terminal probability bounds. -/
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

def activeRoute (o : ℕ+) (p : 0 < τ) (m₀ : ℕ) (θ : ℝ) :=
  selectRoute o p (measuredCap o τ (gridDepth m₀ θ))

theorem sparse_measured (k : ℤ) (p : 0 < τ) (m₀ : 1 < o.val) (a : 0 < θ) (b₀ : θ < 1)
    {g r : ℝ} (hg : 0 < g) (hr : 0 < r) :
    FixedTorusLimit g k r ↔
      SparseFirst o θ k.natAbs (activeRoute o p o.val θ) (activeRoute 1 p o.val θ) ∧
      SparseWords o θ k.natAbs (activeRoute o p o.val θ) :=
  sampled_selection k (reliable_route o p (measured_grows o p (grid_unlimited m₀ a)) _)
    (reliable_route 1 p (measured_grows 1 p (grid_unlimited m₀ a)) _) m₀ a.le b₀ hg hr

theorem sparse_depths (p : 0 < τ) (m₀ : 1 < o.val) (a : 0 < θ) (b₀ : θ < 1)
    (l : L ∈ sizes) :
    let f := measuredCap o τ (gridDepth o.val θ)
    FineCap o f ∧ Tendsto (actualDepth o τ f) (sampledAt (aligned o θ L) id) atTop ∧
    (∀ n : ℕ, ∀ X ∈ separated n, Tendsto (fun x => actualDepth o τ f x.grid)
      (sampledAt (strideNode (blockPower o.val θ) univ X) Observation.grid) atTop) ∧
    Tendsto (fun q => actualDepth 1 τ (measuredCap 1 τ (gridDepth o.val θ)) (refGrid q))
      (sampledAt (aligned o θ L) id) atTop := by
  obtain ⟨e,f₀,h₀,y⟩ := measured_depths p m₀ a b₀ l
  exact ⟨e,f₀.mono_left (sampled_le _ _),fun n X x => (h₀ n X x).mono_left (sampled_le _ _),
    y.mono_left ((sampled_le _ _).trans inf_le_left)⟩

end YMCS.Marked.Shell.LocalPhase
end
