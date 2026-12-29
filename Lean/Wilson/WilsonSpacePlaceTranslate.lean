import WilsonSpacePlaceSpectator
/-!
# Tightness passes to subsequences and controls mixed lag probes
-/
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Filter Finset UniformSpace
open scoped Classical Topology ComplexConjugate ComplexOrder InnerProductSpace
namespace YMCS.Torus.WilsonLoop.Profile.Quadrature.Reconstruction
open YMCS.Marked


open LatticePaths Vacuum
open YMCS.Marked.FiniteLevel.FiveBox SiteCut
open Marked.Ball.Selection Marked.Ball.Slot.PairSum
open Bridge Time

variable {N : ℕ → Shape} {b : ℕ → ℝ} {k : ℕ} {a : ℕ → ℕ}
    {t θ : ℝ} {x : ℕ → ℤ}

variable {v w : ∀ i, Plane.Base (N i)} {Y : ∀ i, Spatial (N i)}
    (d : OpenData N b k (fun i => boxSquare (N i) (a i)) θ atTop)
    (y : OpenData N b k Y θ atTop)


theorem tight_pull {K : ∀ i, Plane.Base (N i) → ℂ} (h : spatialTight N K)
    {f : ℕ → ℕ} (g : Tendsto f atTop atTop) :
    spatialTight (N ∘ f) (fun i => K (f i)) := by
  constructor
  · intro ε p
    obtain ⟨R,r,h₀⟩ := h.1 ε p
    exact ⟨R,r,g.eventually h₀⟩
  intro ε p
  obtain ⟨R,r,h₀⟩ := h.2 ε p
  exact ⟨R,r,g.eventually h₀⟩

def regular (N : ℕ → Shape) (b : ℕ → ℝ) (k : ℕ) (a : ℕ → ℕ) (θ : ℝ) :=
  ∀ f : ℕ → ℕ, Tendsto f atTop atTop →
    ∀ Y : ∀ i, Spatial (N (f i)), OpenData (N ∘ f) (b ∘ f) k Y θ atTop →
      ∀ t ∈ Set.Ioo (0:ℝ) 1, ∀ x : ℕ → ℤ, Near (span (N ∘ f)) atTop x t →
        ∀ v w : ∀ i, Plane.Base (N (f i)), closeSpace (N ∘ f) (fun i => v i - w i) →
          Tendsto (fun i => across (b (f i)) k (atPlace (v i) (a (f i))) (Y i) (x i) -
            across (b (f i)) k (atPlace (w i) (a (f i))) (Y i) (x i)) atTop (𝓝 0)

include d in
theorem regular_of_tight (lt : θ < 1) (h : spatialTight N (antipodal N b k a)) :
    regular N b k a θ := by
  intro f g Y y t s x z v w u
  have r : OpenData (N ∘ f) (b ∘ f) k (fun i => boxSquare (N (f i)) (a (f i))) θ atTop :=
    d.pull g
  refine change_position (a:=a ∘ f) r y lt s z ?_
  exact displacement_limit (antipodal_bounded (a:=a ∘ f) r) (tight_pull h g) u

#print axioms tight_pull
#print axioms regular
#print axioms regular_of_tight
end YMCS.Torus.WilsonLoop.Profile.Quadrature.Reconstruction
