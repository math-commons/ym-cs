import LoopTimeMixedWire
/-!
# Exact stationarity about the common link reflection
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

namespace Mixed
open Bath
open InfiniteBox (StateWord Plan Coordinates entry lattice doubled)
open ThermalBound (Scalar)
variable {C : Family} {l : ℕ} {μ : ℝ} {u : Ultrafilter Index} {Q₀ : ProbabilityMeasure TraceBox}

lemma reflect_addr (s : Stamp N) (x : Site N) :
    LinkRP.reflectSite (x+Plane.join 0 s) + Plane.join 0 s = LinkRP.reflectSite x := by
  funext i
  fin_cases i
  · rw [Pi.add_apply,LinkRP.reflected_space _ (by decide),LinkRP.reflected_space _ (by decide)]
    simp [Plane.join]
    exact add_zero _
  · rw [Pi.add_apply,LinkRP.reflected_space _ (by decide),LinkRP.reflected_space _ (by decide)]
    simp [Plane.join]
    exact add_zero _
  change (-(x 2+s)-1)+s = -x 2-1
  abel

lemma reflect_shift (s : Stamp N) (U : Field N) :
    shiftBy s (LinkRP.reflectField (shiftBy s U)) = LinkRP.reflectField U := by
  funext z
  obtain ⟨x,i⟩ := z
  change LinkRP.reflectField (shiftBy s U) (x+Plane.join 0 s,i) = LinkRP.reflectField U (x,i)
  by_cases h : i = 2
  · subst i
    rw [LinkRP.time,LinkRP.time]
    change (U (LinkRP.reflectSite (x+Plane.join 0 s)-Pi.single 2 1+Plane.join 0 s,2))⁻¹ = _
    rw [sub_add_eq_add_sub,reflect_addr]
  rw [LinkRP.space _ _ h,LinkRP.space _ _ h]
  exact congrArg (fun v => U (v,i)) (reflect_addr s x)

lemma translate_cont {F : Field N → ℂ} (s : Stamp N) (h : Continuous F) :
    Continuous (fun U => F (shiftBy s U)) := by
  exact h.comp (continuous_pi fun _ => continuous_apply _)

theorem plane_symmetry (β : ℝ) (k : ℤ) {F G : Field N → ℂ}
    (a : Continuous F) (b : Continuous G) (s : Stamp N) :
    XJ.innerRP β k G (fun U => F (shiftBy s U)) =
      XJ.innerRP β k (fun U => G (shiftBy s U)) F := by
  let H := fun U => G U * conj (F (shiftBy s (LinkRP.reflectField U)))
  have c : Continuous H := b.mul
    (Complex.continuous_conj.comp ((translate_cont s a).comp XJ.reflect_cont))
  change expectation β k H = _
  rw [← stationary _ _ s c]
  simp only [H,reflect_shift,XJ.innerRP]

end Mixed

#print axioms Mixed.reflect_addr
#print axioms Mixed.reflect_shift
#print axioms Mixed.translate_cont
#print axioms Mixed.plane_symmetry

end YMCS.Torus.WilsonLoop.Time
