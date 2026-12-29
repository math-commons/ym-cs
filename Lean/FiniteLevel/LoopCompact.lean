import LoopJoint
/-!
# A common subsequence for all continuous tests of countably many spatial loops
-/
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Filter Finset
open scoped Classical Topology ComplexConjugate Matrix.Norms.L2Operator
namespace YMCS.Torus.WilsonLoop
open LatticePaths Vacuum
variable {N : Shape}

open Bridge
open YMCS.Marked.FiniteLevel.FiveBox.SiteCut

variable {W : ℕ → Shape} {β : ℕ → ℝ} {l : ℕ}
variable {C : ∀ j, ℕ → Spatial (W j)} {P : ProbabilityMeasure TraceBox} {φ : ℕ → ℕ}


def Converges {W : ℕ → Shape} (β : ℕ → ℝ) (l : ℕ) (C : ∀ j, ℕ → Spatial (W j))
    (φ : ℕ → ℕ) (P : ProbabilityMeasure TraceBox) : Prop :=
  StrictMono φ ∧ ∀ f : TraceBox → ℂ, Continuous f →
    Tendsto (fun j => expectation (β (φ j)) l (fun U => f (profile (C (φ j)) U))) atTop
      (𝓝 (∫ v, f v ∂(P : Measure TraceBox)))

theorem compactness (l : ℕ) (C : ∀ j, ℕ → Spatial (W j))
    (a : ∀ᶠ j in atTop, EvenBox (W j)) (b : ∀ᶠ j in atTop, 1 ≤ β j) :
    ∃ (φ : ℕ → ℕ) (P : ProbabilityMeasure TraceBox), Converges β l C φ P := by
  obtain ⟨m,h⟩ := eventually_atTop.1 (a.and b)
  have step (j : ℕ) := joint (C (m+j)) l (β (m+j))
    (h (m+j) (by omega)).1 (h (m+j) (by omega)).2
  choose ν formula using step
  obtain ⟨P,ψ,mono,t⟩ := CompactSpace.tendsto_subseq ν
  refine ⟨fun j => m+ψ j,P,fun _ _ p => Nat.add_lt_add_left (mono p) _,fun f cf => ?_⟩
  have r := (ProbabilityMeasure.tendsto_iff_forall_integral_rclike_tendsto ℂ).mp t
    (BoundedContinuousFunction.mkOfCompact ⟨f,cf⟩)
  exact r.congr (fun j => (formula (ψ j) f cf).symm)

theorem refinement (h : Refinement W β) (l : ℕ) (C : ∀ j, ℕ → Spatial (W j)) :
    ∃ (φ : ℕ → ℕ) (P : ProbabilityMeasure TraceBox), Converges β l C φ P :=
  compactness l C h.even (h.grows.eventually (eventually_ge_atTop 1))

lemma Converges.moments (t : Converges β l C φ P) {m : ℕ} (i : Fin m → ℕ) :
    Tendsto (fun j => correlator (β (φ j)) l (fun k => (C (φ j) (i k)).toContour)) atTop
      (𝓝 (∫ v, ∏ k, observe (i k) v ∂(P : Measure TraceBox))) := by
  have r := t.2 (fun v => ∏ k, observe (i k) v)
    (continuous_finsetProd _ (fun k _ => observe_cont (i k)))
  simp only [observe_value] at r
  exact r

#print axioms compactness
#print axioms refinement
#print axioms Converges.moments

end YMCS.Torus.WilsonLoop
