import LoopMarginal
/-!
# A positive joint law of any countable family of equal-time loop readings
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


abbrev TraceBox := ℕ → Set.Icc (-1:ℝ) 1

variable (C : ℕ → Spatial N)

def profile (U : Field N) : TraceBox := fun i =>
  ⟨((C i).value U).re,abs_le.mp
    ((Complex.abs_re_le_norm _).trans ((C i).bound U))⟩

def layer (X : Plane.Links N) := profile C (Spatial.fill X)

lemma layer_cont : Continuous (layer C) :=
  continuous_pi fun i => (Complex.continuous_re.comp (C i).cont).subtype_mk _

lemma realization {d : ℕ} (e : (N 2).val = d+1) (U : Field N) :
    layer C (Plane.links e U 0) = profile C U := by
  funext i
  exact Subtype.ext (congrArg Complex.re ((C i).actual e U))

def observe (i : ℕ) (v : TraceBox) : ℂ := ↑(v i).val

lemma observe_cont (i : ℕ) : Continuous (observe i) :=
  Complex.continuous_ofReal.comp (continuous_apply i).subtype_val

lemma observe_value (i : ℕ) (U : Field N) :
    observe i (profile C U) = (C i).value U :=
  Complex.conj_eq_iff_re.mp ((C i).real U)

theorem joint (l : ℕ) (β : ℝ) (a : EvenBox N) (b : 1 ≤ β) :
    ∃ P : ProbabilityMeasure TraceBox, ∀ f : TraceBox → ℂ, Continuous f →
      expectation β l (fun U => f (profile C U)) = ∫ v, f v ∂(P : Measure TraceBox) := by
  obtain ⟨d,e⟩ := even_time a
  let μ := marginal e l β a b
  have q : AEMeasurable (layer C) (μ : Measure (Plane.Links N)) :=
    (layer_cont C).measurable.aemeasurable
  refine ⟨μ.map q,fun f cf => ?_⟩
  have p := marginal_eq e l β a b (f:=fun X => f (layer C X)) (cf.comp (layer_cont C))
  rw [ProbabilityMeasure.toMeasure_map,integral_map q cf.aestronglyMeasurable]
  simpa only [realization] using p

#print axioms layer_cont
#print axioms realization
#print axioms observe_cont
#print axioms observe_value
#print axioms joint

end YMCS.Torus.WilsonLoop
