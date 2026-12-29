import LoopOperators
import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import Mathlib.MeasureTheory.Function.ContinuousMapDense
/-!
# Products of normalized loop coordinates generate the continuous test algebra
-/
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Filter Finset
open scoped Classical Topology ComplexConjugate Matrix.Norms.L2Operator
namespace YMCS.Torus.WilsonLoop
open LatticePaths Vacuum
variable {N : Shape}

namespace Joint

def generator (i : ℕ) : C(TraceBox,ℂ) := ⟨observe i,observe_cont i⟩

def monomial (I : List ℕ) : C(TraceBox,ℂ) := (I.map generator).prod

lemma mono_eval (I : List ℕ) (v : TraceBox) :
    monomial I v = (I.map (fun i => observe i v)).prod := by
  induction I with
  | nil => simp [monomial]
  | cons i I ih =>
    rw [show monomial (i::I) = generator i * monomial I from by simp [monomial],
      ContinuousMap.mul_apply,ih,List.map_cons,List.prod_cons]
    rfl

lemma star_mono (I : List ℕ) : star (monomial I) = monomial I := by
  ext1 v
  rw [ContinuousMap.star_apply,mono_eval]
  induction I with
  | nil => simp
  | cons i I ih =>
    rw [List.map_cons,List.prod_cons,star_mul',ih]
    exact congrArg (· * _) ((coordinate i).real v)

def polynomial : StarSubalgebra ℂ C(TraceBox,ℂ) where
  toSubalgebra := Algebra.adjoin ℂ (Set.range monomial)
  star_mem' := by
    change Algebra.adjoin ℂ (Set.range monomial) ≤ star (Algebra.adjoin ℂ (Set.range monomial))
    apply Algebra.adjoin_le
    rintro _ ⟨I,rfl⟩
    exact Algebra.subset_adjoin ⟨I,(star_mono I).symm⟩

lemma span_eq :
    polynomial.toSubalgebra.toSubmodule = Submodule.span ℂ (Set.range monomial) := by
  apply Algebra.adjoin_eq_span_of_subset
  intro a ha
  apply Submodule.subset_span
  induction ha using Submonoid.closure_induction with
  | mem _ h => exact h
  | one => exact ⟨[],by simp [monomial]⟩
  | mul _ _ _ _ ha hb =>
    obtain ⟨I,rfl⟩ := ha
    obtain ⟨J,rfl⟩ := hb
    exact ⟨I++J,by simp [monomial]⟩

lemma separates : polynomial.SeparatesPoints := by
  intro x y n
  rw [Ne,funext_iff,not_forall] at n
  obtain ⟨i,h⟩ := n
  refine ⟨_,⟨monomial [i],Algebra.subset_adjoin ⟨[i],rfl⟩,rfl⟩,?_⟩
  change monomial [i] x ≠ monomial [i] y
  intro e
  apply h
  apply Subtype.ext
  simpa [mono_eval,observe] using e

theorem dense :
    (Submodule.span ℂ (Set.range monomial)).topologicalClosure = ⊤ := by
  rw [← span_eq]
  have e := ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints
    polynomial separates
  exact congrArg (fun T => T.toSubalgebra.toSubmodule) e

end Joint

#print axioms Joint.mono_eval
#print axioms Joint.star_mono
#print axioms Joint.span_eq
#print axioms Joint.separates
#print axioms Joint.dense

end YMCS.Torus.WilsonLoop
