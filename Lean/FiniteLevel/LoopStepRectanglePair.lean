import LoopStepRectangleCentered
/-!
# A common pair-insertion approximation implies uniform mesh estimates
-/
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Filter Finset
open scoped Classical Topology ComplexConjugate
namespace YMCS.Torus.WilsonLoop.Time
open LatticePaths Vacuum
variable {N : Shape}
open Bridge YMCS.Marked.FiniteLevel.FiveBox SiteCut
open scoped ComplexOrder
open YMCS.Marked

namespace Step
open Reference Vacuum.Forest

namespace Creutz
open WilsonSlice (Mat)
variable {n : ℕ} {f : ℕ → ℝ}

/-- Two marked slices account for the two missing powers. -/
def PairApprox (n : ℕ) (f : ℕ → ℝ) : Prop :=
  ∃ P : ℕ → ℕ → ℂ, (∀ j, ∃ (I : Type) (_ : Fintype I) (_ : DecidableEq I)
    (A V : Mat I), A.PosSemidef ∧ ∀ r, r ≤ n → P j r = Beam.pair A V Vᴴ r (n-r)) ∧
    ∀ r, r ≤ n → Tendsto (fun j => P j r) atTop (𝓝 (f r : ℂ))

theorem PairApprox.spectral (a : PairApprox n f) : Spectral n f := by
  obtain ⟨P,h,t⟩ := a
  have w (j : ℕ) : ∃ D : Beam.Table n, ∀ r, r ≤ n → P j r = (D.sum r : ℂ) := by
    obtain ⟨I,i,d,A,V,u,y⟩ := h j
    obtain ⟨w,U,g,l⟩ := Beam.eigen V u
    let D : Beam.Table n :=
      ⟨I × I,inferInstance,fun i => ‖U i.1 i.2‖^2,fun i => w i.1,fun i => w i.2,
       fun _ => sq_nonneg _,fun _ => g _,fun _ => g _⟩
    refine ⟨D,fun r e => ?_⟩
    rw [y r e,l,Beam.Table.sum]
    simp only [D,Fintype.sum_prod_type,Complex.ofReal_sum]
  choose D k using w
  refine ⟨D,fun r e => ?_⟩
  have g := (Complex.continuous_re.tendsto _).comp (t r e)
  simp only [Function.comp_def,k _ r e,Complex.ofReal_re] at g
  exact g

end Creutz

end Step

#print axioms Step.Creutz.PairApprox.spectral

end YMCS.Torus.WilsonLoop.Time
