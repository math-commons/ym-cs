import SeamCovariance
/-!
# Integrate translated slices without fixing a basis for translations
Haar invariance of the spatial change of variables yields the product
law for the finite auxiliary matrices.
-/
set_option autoImplicit false
noncomputable section
open Filter Real
open scoped Topology Classical
namespace YMCS.Marked.FiniteLevel
namespace FiveBox
open Torus Five.Exterior Five.Exterior.Slab InfiniteBox

open Finset

namespace Momentum
open Matrix MeasureTheory Torus.Bridge Torus.Bridge.Strip WilsonSlice
open scoped ComplexOrder MatrixOrder ComplexConjugate Matrix.Norms.Operator
attribute [local instance] mENorm
variable {X I J : Type} [TopologicalSpace X] [MeasurableSpace X]
  [Fintype I] [Fintype J] {μ : Measure X} {q : ℕ}
  {Q : X → Matrix I J ℂ} {M : X → Matrix J J ℂ}
variable {u : Motion q μ J}

lemma rearranged {A B E : Type} [MeasurableSpace A] [MeasurableSpace B]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {α : Measure A} {β : Measure B} {f : A → B} {g : B → E}
    (p : MeasurePreserving f α β) (h : Integrable g β) :
    (∫ x, g (f x) ∂α) = ∫ y, g y ∂β := by
  rw [← p.map_eq,integral_map p.measurable.aemeasurable]
  rw [p.map_eq]
  exact h.aestronglyMeasurable

def transferMatrix (u : Motion q μ J) (Q : X → Matrix I J ℂ)
    (M : X → Matrix J J ℂ) (m : ℤ) :=
  ∫ x, entrance u Q M m x ∂μ

namespace Covariant

lemma continuous (a : Covariant u Q M) (m : ℤ) : Continuous (entrance u Q M m) :=
  (((a.links.matrix_mul a.slice).matrix_mul continuous_const).matrix_mul
    (a.links.comp (u.cont (-m))).matrix_conjTranspose)

variable [CompactSpace X] [BorelSpace X] [IsProbabilityMeasure μ]

lemma int (a : Covariant u Q M) (m : ℤ) : Integrable (entrance u Q M m) μ :=
  (a.continuous m).integrable_of_hasCompactSupport (.of_compactSpace _)

lemma transpose (a : Covariant u Q M) (m : ℤ) :
    (transferMatrix u Q M m)ᴴ = transferMatrix u Q M (-m) := by
  have h := (a.continuous m).matrix_conjTranspose.integrable_of_hasCompactSupport
    (μ:=μ) (.of_compactSpace _)
  rw [transferMatrix,← mean_adj (a.int m) h,← rearranged (u.law m) h,transferMatrix]
  exact integral_congr_ae (Eventually.of_forall (a.reverse m))

variable [SecondCountableTopology X]

lemma int_pair (a : Covariant u Q M) (m n : ℤ) :
    Integrable (fun z : X × X => entrance u Q M m z.2 * entrance u Q M n z.1)
      (μ.prod μ) :=
  ((a.continuous m).comp continuous_snd |>.matrix_mul
    ((a.continuous n).comp continuous_fst)).integrable_of_hasCompactSupport (.of_compactSpace _)

lemma combine (a : Covariant u Q M) (m n : ℤ) :
    transferMatrix u Q M m * transferMatrix u Q M n =
    transferMatrix u Q M (m+n) * transferMatrix u Q M 0 := by
  unfold transferMatrix
  have law := (u.law n).prod (MeasurePreserving.id μ)
  rw [← matrix_pair (a.int n) (a.int m) (a.int_pair m n),
    ← matrix_pair (a.int 0) (a.int (m+n)) (a.int_pair (m+n) 0),
    ← rearranged law (a.int_pair m n)]
  exact integral_congr_ae (Eventually.of_forall (fun z => a.pair m n z.2 z.1))

theorem algebra (a : Covariant u Q M) : Algebra q (transferMatrix u Q M) := by
  refine ⟨a.width,?_,a.transpose,a.combine,mean_pos (a.int 0) (fun x => ?_)⟩
  · intro m
    rw [transferMatrix,transferMatrix,entrance_period u Q M m]
  rw [a.plain]
  exact (a.positive x).mul_mul_conjTranspose_same _

end Covariant
end Momentum

#print axioms Momentum.rearranged
#print axioms Momentum.Covariant.continuous
#print axioms Momentum.Covariant.int
#print axioms Momentum.Covariant.transpose
#print axioms Momentum.Covariant.int_pair
#print axioms Momentum.Covariant.combine
#print axioms Momentum.Covariant.algebra

end FiveBox
end YMCS.Marked.FiniteLevel
