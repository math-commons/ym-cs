import PriceLimit
set_option autoImplicit false
open Real Finset Filter
open scoped Topology Classical
namespace YMCS.Torus.ObservationGrid
noncomputable section
open Refinements
variable {l : ℕ+} {R g b s : ℝ} {k : ℤ} {L : Period}

open Bridge.Chart
variable {a : ℕ → ℝ} {w : ℕ → ℝ} {f : Period → ℝ} {x : ℝ} {M : Shape}

def slide (f : Period → ℝ) (z : ℝ) := fun L => f L + massVol L*z

lemma Profile.move (h : Profile a w g k f) (p : ∀ i, 0 < a i)
    (z : Tendsto (meanDiff a w g k) atTop (𝓝 x)) :
    Profile a (truePrice a g k) g k (slide f x) := by
  refine ⟨h.1.add ?_,?_⟩
  · unfold massVol
    fun_prop
  intro L b
  obtain ⟨u,t⟩ := h.2 L b
  exact ⟨u,(t.add ((vol_limit a L).mul (z.comp (grows p L)))).congr
    (fun i => (switch_price p w g k i).symm)⟩

def CanonicalPrices (k : ℤ) :=
  ∀ g : ℝ, 0 < g → ∀ a : ℕ → ℝ, (∀ i, 0 < a i) → Tendsto a atTop (𝓝[>] 0) →
    ∃ (φ : ℕ → ℕ) (f : Period → ℝ), StrictMono φ ∧ Growth f ∧
      Profile (a ∘ φ) (truePrice (a ∘ φ) g k) g k f ∧ SelectedLimit (a ∘ φ) g k f

theorem canonical (s : CompactPrices k) (b : SurfaceBound k) : CanonicalPrices k := by
  intro g q a p v
  obtain ⟨φ,w,f,u,y,_⟩ := s _ q _ p v
  have z := v.comp u.tendsto_atTop
  have r (i) : 0 < (a ∘ φ) i := p _
  obtain ⟨x,m⟩ := y.density b q r z
  have w := y.move r m
  exact ⟨φ,_,u,w.growth r q b,w,w.actual q z⟩

end
end YMCS.Torus.ObservationGrid
