import LoopTimeChargeWinding
/-!
# Haar colour components at one site and two distinct sites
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

namespace Charge
open scoped MatrixOrder Matrix.Norms.Operator
attribute [local instance] Strip.mENorm
open WilsonSlice (Mat)
variable {I J : Type} [Fintype I] [Fintype J]

open Plane
open Vacuum.Forest.Coupling
variable {n j k m : ℕ} {β : ℝ}

lemma site_integral (x : Base N) {f : SU → ℂ} (u : Continuous f) :
    (∫ a, f (a x) ∂upright N) = ∫ h, f h ∂haar := by
  have p : MeasurePreserving (fun a : Line N => a x) (upright N) haar :=
    preserve (continuous_apply x) rfl (fun _ _ => rfl) (fun g => ⟨fun _ => g,rfl⟩)
  rw [← p.map_eq,integral_map p.measurable.aemeasurable u.aestronglyMeasurable]

lemma sites_integral {x y : Base N} (a : x ≠ y) {f g : SU → ℂ}
    (u : Continuous f) (v : Continuous g) :
    (∫ h, f (h x) * g (h y) ∂upright N) =
      (∫ h, f h ∂haar) * (∫ h, g h ∂haar) := by
  have p : MeasurePreserving (fun a : Line N => (a x,a y)) (upright N) (haar.prod haar) := by
    refine preserve ((continuous_apply _).prodMk (continuous_apply _)) rfl (fun _ _ => rfl) ?_
    exact fun z => ⟨fun i => if i = x then z.1 else z.2,by simp [a.symm]⟩
  have b : Continuous (fun z : SU × SU => f z.1 * g z.2) :=
    (u.comp continuous_fst).mul (v.comp continuous_snd)
  rw [← integral_prod_mul f g,← p.map_eq,integral_map p.measurable.aemeasurable b.aestronglyMeasurable]

end Charge

#print axioms Charge.site_integral
#print axioms Charge.sites_integral

end YMCS.Torus.WilsonLoop.Time
