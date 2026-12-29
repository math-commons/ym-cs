import MeanSubsequence
/-!
# The same subsequence and law for every coordinatewise equivalent loop family
-/
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Filter Finset
open scoped Classical Topology ComplexConjugate Matrix.Norms.L2Operator
namespace YMCS.Torus.WilsonLoop.Average
open LatticePaths Vacuum Bridge
open YMCS.Marked.FiniteLevel.FiveBox
open SiteCut SiteCut.MomentCap
variable {N : Shape} {d : ℕ} {β : ℝ} {l : ℕ}


variable {W : ℕ → Shape} {b : ℕ → ℝ}
variable {C D : ∀ j, ℕ → Spatial (W j)} {P : ProbabilityMeasure TraceBox} {φ : ℕ → ℕ}

theorem matchSq.continuous_tests (h : matchSq b l C D) (t : Refinement W b)
    {f : TraceBox → ℂ} (cf : Continuous f) :
    Tendsto (fun j => reading b l C f j - reading b l D f j) atTop (𝓝 0) :=
  extract fun _ z => h.subseq t z cf

theorem matchSq.same_law (h : matchSq b l C D) (t : Refinement W b)
    (a : Converges b l C φ P) : Converges b l D φ P := by
  refine ⟨a.1,fun f cf => ?_⟩
  have q := (h.continuous_tests t cf).comp a.1.tendsto_atTop
  have v := (a.2 f cf).sub q
  simpa only [Function.comp_def,reading,sub_sub_cancel,sub_zero] using v

def negligible (b : ℕ → ℝ) (C D : ∀ j, ℕ → Spatial (W j)) :=
  ∀ i, ∃ m : ℕ → ℕ, (∀ᶠ j in atTop, Between (C j i) (D j i) (m j)) ∧
    Tendsto (fun j => (m j:ℝ)^2 * (Real.log (b j)/b j)) atTop (𝓝 0)

theorem negligible.squares (h : negligible b C D) (t : Refinement W b) (l : ℕ) :
    matchSq b l C D := by
  intro i
  obtain ⟨m,p,q⟩ := h i
  exact patch_limit t l p q

theorem negligible.same_law (h : negligible b C D) (t : Refinement W b)
    (a : Converges b l C φ P) : Converges b l D φ P :=
  (h.squares t l).same_law t a

theorem negligible.common (t : Refinement W b) (C : ∀ j, ℕ → Spatial (W j)) (l : ℕ) :
    ∃ (φ : ℕ → ℕ) (P : ProbabilityMeasure TraceBox), Converges b l C φ P ∧
      ∀ D : ∀ j, ℕ → Spatial (W j), negligible b C D → Converges b l D φ P := by
  obtain ⟨ψ,Q,s⟩ := refinement t l C
  exact ⟨ψ,Q,s,fun _ h => h.same_law t s⟩

#print axioms matchSq.continuous_tests
#print axioms matchSq.same_law
#print axioms negligible.squares
#print axioms negligible.same_law
#print axioms negligible.common

end YMCS.Torus.WilsonLoop.Average
