import WallAlgebra
/-!
# The real kernel pairing and its integrated Cauchy bound
-/
set_option autoImplicit false
noncomputable section
open Filter Real MeasureTheory Matrix Finset
open scoped Topology Classical ComplexConjugate MatrixOrder ComplexOrder
namespace YMCS.Marked.FiniteLevel
namespace FiveBox
open Torus Torus.Bridge Torus.Bridge.Strip WilsonSlice

namespace Wall
variable {X G J : Type} [Fintype J] [TopologicalSpace X] [TopologicalSpace G]

lemma dot_cont : Continuous (fun v : Mat J × Mat J => dot v.1 v.2) :=
  Complex.continuous_re.comp (continuous_fst.matrix_conjTranspose.matrix_mul continuous_snd).matrix_trace

lemma continuous_int {Y : Type} [MeasurableSpace Y] [TopologicalSpace Y]
    [BorelSpace Y] [CompactSpace Y] {ξ : Measure Y} [IsFiniteMeasure ξ]
    {f : Y → ℝ} (h : Continuous f) : Integrable f ξ :=
  h.integrable_of_hasCompactSupport (.of_compactSpace _)

lemma quadratic_average {Y : Type} [MeasurableSpace Y] [TopologicalSpace Y]
    [BorelSpace Y] [CompactSpace Y] {ξ : Measure Y} [IsFiniteMeasure ξ]
    {a b c : Y → ℝ} (u : Continuous a) (v : Continuous b) (w : Continuous c)
    (p : ∀ y, ∀ t : ℝ, 0 ≤ t*t*a y + 2*t*b y + c y) (t : ℝ) :
    0 ≤ t*t*(∫ y, a y ∂ξ) + 2*t*(∫ y, b y ∂ξ) + ∫ y, c y ∂ξ := by
  have i := (continuous_int (ξ:=ξ) u).const_mul (t*t)
  have j := (continuous_int (ξ:=ξ) v).const_mul (2*t)
  have s : Integrable (fun y => t*t*a y + 2*t*b y) ξ := i.add j
  rw [← integral_const_mul,← integral_const_mul,← integral_add i j,
    ← integral_add s (continuous_int w)]
  exact integral_nonneg fun x => p x t

namespace Kernel

variable [MeasurableSpace X] [BorelSpace X] [CompactSpace X] [SecondCountableTopology X]
  {μ : Measure X} [IsFiniteMeasure μ] (K L : Kernel X J)

def pairing (μ : Measure X) := ∫ x, ∫ y, dot (K.run y x) (L.run y x) ∂μ ∂μ

lemma mass_prod :
    K.mass μ = ∫ z : X × X, size (K.run z.2 z.1) ∂μ.prod μ :=
  (integral_prod _ (continuous_int (size_cont.comp (K.smooth continuous_snd continuous_fst)))).symm

lemma pair_prod :
    K.pairing L μ = ∫ z : X × X, dot (K.run z.2 z.1) (L.run z.2 z.1) ∂μ.prod μ :=
  (integral_prod _ (continuous_int (dot_cont.comp
    ((K.smooth continuous_snd continuous_fst).prodMk (L.smooth continuous_snd continuous_fst))))).symm

theorem cs :
    (K.pairing L μ)^2 ≤ K.mass μ * L.mass μ := by
  rw [pair_prod,mass_prod,mass_prod]
  apply quadratic
  have u : Continuous (fun z : X × X => K.run z.2 z.1) := K.smooth continuous_snd continuous_fst
  have v : Continuous (fun z : X × X => L.run z.2 z.1) := L.smooth continuous_snd continuous_fst
  apply quadratic_average (size_cont.comp u) (dot_cont.comp (u.prodMk v)) (size_cont.comp v)
  intro z t
  exact (size_form (K.run z.2 z.1) (L.run z.2 z.1) t) ▸
    size_nn ((t:ℂ) • K.run z.2 z.1 + L.run z.2 z.1)

end Kernel

#print axioms dot_cont
#print axioms quadratic_average
#print axioms Kernel.mass_prod
#print axioms Kernel.pair_prod
#print axioms Kernel.cs

end Wall
end FiveBox
end YMCS.Marked.FiniteLevel
