import ParityHighBudget
import ParityRadialThird
/-!
# Radial bounds for the three physical high-field quadratics

These bounds concern the full polynomials, without clipping the argument.
-/
set_option autoImplicit false
noncomputable section
open Filter Topology Finset MeasureTheory
open scoped Classical ComplexConjugate
namespace YMCS.Torus.ParityClover.Bare
open Vacuum Vacuum.Slice Vacuum.Slice.Continuation Cells Vacuum.Comparison
open YMCS.Marked.XJ.Match.Compatible
open Vacuum.Slice.Continuation.Combined.Axial
open Vacuum.Slice.Continuation.Combined.Axial.RegularCover
open YMCS.Curvature.Jet
open YMCS.Ward.Path YMCS.HighForm.Series
open PairStep.Inherited
open YMCS.Curvature.Block
variable {s : PairStep 1}
open Response Matching Conditioned
variable {r : PairStep.Inherited s} (v : Resolution r)
open Sparse
variable {a β d : ℝ} {m : ℕ+} {x : Site (fine s.l s.M)} {e : Label}

def leafMap {N : Shape} (y : Site N) (i c : Axis) : Fields N →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap {
    toFun := fun A => Clover.flux A y i c
    map_add' := by
      intro a b
      simp only [Clover.flux,Clover.petal,Pi.smul_apply,Pi.add_apply,
        smul_eq_mul,Fintype.sum_bool]
      ring
    map_smul' := by
      intro t a
      simp only [Clover.flux,Clover.petal,Pi.smul_apply,Pi.add_apply,smul_eq_mul,
        RingHom.id_apply,Fintype.sum_bool]
      ring }

theorem leading_poly {N : Shape} (y : Site N) (b : Label) :
    Poly (fun A => Clover.leading A y b) :=
  Poly.sum univ _ (fun c _ => (Poly.lin (leafMap y b.val.1 c)).mul
    (Poly.lin (leafMap y b.val.2 c)))

theorem leading_scale {N : Shape} (y : Site N) (b : Label) (t : ℝ) (A : Fields N) :
    Clover.leading (t • A) y b = t^2 * Clover.leading A y b := by
  rw [Clover.leading,Clover.leading,mul_sum]
  refine sum_congr rfl fun c _ => ?_
  change leafMap y b.val.1 c (t • A) * leafMap y b.val.2 c (t • A) =
    _ * (leafMap y b.val.1 c A * leafMap y b.val.2 c A)
  rw [map_smul,map_smul,smul_eq_mul,smul_eq_mul]
  ring

lemma high_cont : Continuous (highField (pairCore v)) := by
  obtain ⟨W,_,e⟩ := high_schur v
  rw [funext e]
  exact (Route.highMap W).continuous.comp (PiLp.continuous_toLp _ _)

lemma high_scale (t : ℝ) (X : Modes s.l s.M) :
    highField (pairCore v) (t • X) = t • highField (pairCore v) X := by
  obtain ⟨W,_,e⟩ := high_schur v
  rw [e,e,WithLp.toLp_smul,map_smul]

theorem phase_growth (bare : s.laws = Laws.start _ s.β 1) :
    Growth (phaseAt v) (owners s) 1 := by
  refine homogeneous_bound (by unfold owners; positivity)
    ((Wilson.quadratic_poly _).continuous.comp (high_cont v)) ?_
    (fun X h => phase_unit v X bare ⟨h,by simp⟩)
  intro t X
  simp only [phaseAt,high_scale,Wilson.quadratic,map_smul,
    _root_.smul_apply,smul_eq_mul]
  ring

theorem mark_growth (i : Fin 2) (f : s.φ i = field a β 1 m d e x) :
    Growth (markAt v a β d x e) (s.w i * (owners s + 2)) 1 := by
  have w := s.wp i
  refine homogeneous_bound (by unfold owners; positivity)
    (((leading_poly x e).continuous.comp (high_cont v)).const_mul (multiplier a β d))
    ?_ (fun X h => clover_unit v X i f ⟨h,by simp⟩)
  intro t X
  rw [markAt,high_scale,leading_scale,markAt]
  ring

#print axioms leading_poly
#print axioms leading_scale
#print axioms phase_growth
#print axioms mark_growth
end YMCS.Torus.ParityClover.Bare
end
