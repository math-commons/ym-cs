import LoopTimeCriterion
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
/-!
# A functional calculus on one fixed compact spectral interval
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

open scoped NNReal InnerProductSpace
open Grid (Data)
open History
variable {S : Data}
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable {φ : History → E}

namespace Transfer
variable (A : CommonTime.Flow E)

abbrev Band := Set.Icc (0:ℝ) 1
variable [CompleteSpace E]

lemma spectral_bound {z : ℝ} (h : z ∈ spectrum ℝ (A.T 1)) : z ∈ Band := by
  have a : IsSelfAdjoint (A.T 1) := adjoint_eq A 1
  have p := (StarOrderedRing.nonneg_iff_spectrum_nonneg (R:=ℝ) _ a).mp (positive A 1) z h
  refine ⟨p,?_⟩
  rcases subsingleton_or_nontrivial E with e|e
  · exact False.elim (spectrum.mem_iff.mp h (show IsUnit _ by
      rw [show (algebraMap ℝ (E →L[ℂ] E)) z - A.T 1 = 1 from
        ContinuousLinearMap.ext (fun _ => Subsingleton.elim _ _)]
      exact isUnit_one))
  have b := (spectrum.norm_le_norm_of_mem h).trans (short A 1)
  rwa [Real.norm_eq_abs,abs_of_nonneg p] at b

def embed : C(↥(spectrum ℝ (A.T 1)),Band) :=
  ⟨fun z => ⟨z.1,spectral_bound A z.2⟩,continuous_subtype_val.subtype_mk _⟩

def calculus : C(Band,ℝ) →⋆ₐ[ℝ] (E →L[ℂ] E) :=
  (cfcHom (R:=ℝ) (show IsSelfAdjoint (A.T 1) from adjoint_eq A 1)).comp
    (ContinuousMap.compStarAlgHom' ℝ ℝ (embed A))

lemma calculus_positive {f : C(Band,ℝ)} (h : 0 ≤ f) : 0 ≤ calculus A f :=
  (cfcHom_nonneg_iff (R:=ℝ) (show IsSelfAdjoint (A.T 1) from adjoint_eq A 1)).mpr
    (show 0 ≤ f.comp (embed A) from fun x => h (embed A x))

def mode (t : ℝ≥0) : C(Band,ℝ) :=
  ⟨fun z => z.val ^ (t:ℝ), (Real.continuous_rpow_const t.coe_nonneg).comp continuous_subtype_val⟩

lemma calculus_mode (t : ℝ≥0) : calculus A (mode t) = A.T t := by
  rw [power A t,CFC.rpow_eq_cfc_real (positive A 1),
    cfc_apply _ _ (show IsSelfAdjoint (A.T 1) from adjoint_eq A 1)
      (Real.continuous_rpow_const t.coe_nonneg).continuousOn]
  rfl

lemma mode_nonneg (t : ℝ≥0) (z : Band) : 0 ≤ mode t z := Real.rpow_nonneg z.property.1 _

lemma mode_le (t : ℝ≥0) (z : Band) : mode t z ≤ 1 :=
  Real.rpow_le_one z.property.1 z.property.2 t.coe_nonneg

end Transfer

#print axioms Transfer.spectral_bound
#print axioms Transfer.calculus_positive
#print axioms Transfer.calculus_mode
#print axioms Transfer.mode_nonneg
#print axioms Transfer.mode_le

end YMCS.Torus.WilsonLoop.Time
