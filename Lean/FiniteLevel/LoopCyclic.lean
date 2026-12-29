import LoopPolynomial
/-!
# Cyclicity of the vector representing the limiting equal-time moments
-/
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Filter Finset
open scoped Classical Topology ComplexConjugate Matrix.Norms.L2Operator
namespace YMCS.Torus.WilsonLoop
open LatticePaths Vacuum
variable {N : Shape}

namespace Joint
open Submodule

variable (P : ProbabilityMeasure TraceBox)

lemma monomial_Lp (I : List ℕ) :
    (ContinuousMap.toLp 2 (P : Measure TraceBox) ℂ (monomial I) : Space P) =
      word P I (base P) := by
  apply Lp.ext
  filter_upwards [ContinuousMap.coeFn_toLp (p:=2) (𝕜:=ℂ) (P : Measure TraceBox) (monomial I),
    word_ae P I] with v u h
  exact u.trans ((mono_eval I v).trans h.symm)

theorem cyclic :
    (span ℂ (Set.range fun I => word P I (base P))).topologicalClosure = ⊤ := by
  have q := (ContinuousMap.toLp_denseRange ℂ (P : Measure TraceBox) ℂ
    (by norm_num : (2:ENNReal) ≠ ⊤)).topologicalClosure_map_submodule dense
  rw [Submodule.map_span] at q
  have h : (ContinuousMap.toLp 2 (P : Measure TraceBox) ℂ : C(TraceBox,ℂ) →L[ℂ] Space P) ''
      Set.range monomial = Set.range (fun I => word P I (base P)) := by
    rw [← Set.range_comp]
    simp only [Function.comp_def,monomial_Lp]
  rw [← h]
  exact q

end Joint

#print axioms Joint.monomial_Lp
#print axioms Joint.cyclic

end YMCS.Torus.WilsonLoop
