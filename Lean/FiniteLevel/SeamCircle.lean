import SeamVariation
/-!
# Complex phase control for arbitrary orientations of the spatial slices
-/
set_option autoImplicit false
noncomputable section
open Filter Real MeasureTheory Finset
open scoped Topology Classical ComplexConjugate ComplexOrder
namespace YMCS.Marked.FiniteLevel.Flow
open Torus Torus.ObservationGrid Five.Exterior Five.Exterior.Slab InfiniteBox
open OneSquare OneSquare.Thin LimitRank Torus.ShortTrace
open FiveBox FiveBox.CapSignal
open InfiniteBox.FiniteRead.Fusion InfiniteBox.FiniteRead.Fusion.Strong.Eight
open Stencil
variable {N M : Shape} {β x y C δ : ℝ} {k : ℤ} {l n m r j : ℕ} {P : Period → ℝ}
open FiveBox.SiteCut FiveBox.LocalDet Torus.Vacuum.Forest
variable {D c : ℝ}
open Physical
namespace Seam
variable {Y : Probe N} {F G : Test N} {a r : ℝ}
variable {cut : SiteCut.Cut N}
variable {t : Date cut}
variable {I : Type} {lmt : Filter I} {W : I → Shape} {b g : I → ℝ} {L : Period}
variable {i : Axis} {z : ℂ} {d : ℕ}
open Torus.WilsonLoop.Time Torus.WilsonLoop.Time.Ribbon Mirror.Perturb
variable {u : C(ℝ,ℂ)} {S : Finset (Place N)}

def functional (β : ℝ) (k : ℤ) (A : List (Layer N i)) : Probe N →L[ℂ] ℂ :=
  (Ribbon.pairing β k []).comp (ContinuousLinearMap.mul ℂ (Probe N) (witness A))

lemma functional_apply (β : ℝ) (k : ℤ) (A : List (Layer N i)) (Y : Probe N) :
    functional β k A Y = expectation β k (fun U => Layer.eval A U * Y U) := by
  change Ribbon.pairing β k [] (witness A * Y) = _
  simp only [pairing_apply,Layer.nil,one_mul]
  rfl

theorem circle (d : EvenBox N) (b : 4 ≤ β) (p : Prices 1 D)
    (w : Mirror.Funded N β k D c) (h : ∀ x, ‖u x‖ ≤ 1) (S : Finset (Place N))
    (A : List (Layer N i)) :
    ‖functional β k A (Ribbon.polynomial β u S 0)‖ ≤ (Real.exp c * 4)^S.card := by
  let F := functional β k A
  change ‖(F ∘ WilsonLoop.Time.Ribbon.polynomial β u S) 0‖ ≤ _
  refine Ribbon.disk (F.differentiable.comp (WilsonLoop.Time.Ribbon.analytic _ _ _)) fun z hz => ?_
  have a : Continuous (faceWeight β u z) := by
    unfold faceWeight radiusFactor
    fun_prop
  have y (x : ℝ) : 0 ≤ faceWeight β u z x :=
    mul_nonneg (Real.exp_pos _).le (inner_bound (h x) hz).1
  have e (x : ℝ) (_ : 0 ≤ x) : faceWeight β u z x ≤ 4 * Real.exp (β/2*x) := by
    rw [faceWeight,mul_comm]
    exact mul_le_mul_of_nonneg_right (inner_bound (h x) hz).2 (Real.exp_pos _).le
  have v := Mirror.envelope d p b w (by norm_num : (0:ℝ)<4) a y e A (unitSources N) S
  let g := fun U => Layer.eval A U * ↑(∏ e ∈ S, faceWeight β u z (SiteCut.mark true e U))
  have j : F (WilsonLoop.Time.Ribbon.polynomial β u S z) = z^S.card * expectation β k g := by
    rw [show F = functional β k A from rfl,functional_apply,← Half.factor_out]
    apply congrArg (expectation _ _)
    funext U
    rw [on_circle _ _ _ hz]
    unfold g
    ring
  rw [Function.comp_apply,j,norm_mul,norm_pow,hz,one_pow,one_mul]
  simpa [unitSources,Sources.eval,g] using v


#print axioms functional_apply
#print axioms circle

end Seam

end YMCS.Marked.FiniteLevel.Flow
