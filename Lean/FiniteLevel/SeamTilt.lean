import SeamTransform
/-!
# An exact real change of coupling with the energy centered at the starting point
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

def tilt (N : Shape) (β x : ℝ) := β - x * (β / V N)

def factorAt (N : Shape) (β : ℝ) (k : ℤ) (x : ℝ) :=
  Complex.exp (-(x:ℂ) * ↑(intensiveMean N k β))

lemma tilted (β : ℝ) (k : ℤ) (x : ℝ) (U : Torus.Field N) :
    density β k U * Complex.exp (x * source k β U) =
      density (tilt N β x) k U * factorAt N β k x := by
  simp only [density,Torus.gauge,Complex.ofReal_exp,Complex.ofReal_neg,Complex.ofReal_mul,
    Physical.source,centeredEnergy,tilt,factorAt,intensiveMean,Complex.ofReal_sub]
  rw [mul_right_comm,mul_right_comm (Complex.exp _) (determinant _ _) (Complex.exp _),
    ← Complex.exp_add,← Complex.exp_add]
  congr 2
  ring

lemma mixed_tilt (β : ℝ) (k : ℤ) (Y : Probe N) (x : ℝ) :
    mixed β k Y 0 x =
      (∫ U, density (tilt N β x) k U * Y U ∂prior N) * factorAt N β k x / Z N β k := by
  rw [mixed_value,expectation,← integral_mul_const]
  refine congrArg (fun z : ℂ => z / Z N β k) (integral_congr_ae (ae_of_all _ fun U => ?_))
  dsimp only
  rw [mul_left_comm,tilted]
  ring

lemma plain_tilt (N : Shape) (β : ℝ) (k : ℤ) (x : ℝ) :
    mixed β k (1 : Probe N) 0 x =
      Z N (tilt N β x) k * factorAt N β k x / Z N β k := by
  simp only [mixed_tilt,ContinuousMap.one_apply,mul_one,Torus.Z]

theorem tilted_reading (Y : Probe N) (k : ℤ) (b : 0 ≤ β) (g : 0 ≤ tilt N β x) :
    expectation (tilt N β x) k Y = mixed β k Y 0 x / mixed β k (1 : Probe N) 0 x := by
  have h := Mirror.Perturb.nonzero N k b
  have a := Mirror.Perturb.nonzero N k g
  have y : factorAt N β k x ≠ 0 := Complex.exp_ne_zero _
  rw [mixed_tilt,plain_tilt,expectation]
  field_simp

theorem tilted_product (Y : Probe N) (k : ℤ) (g : 0 ≤ tilt N β x) :
    mixed β k Y 0 x = expectation (tilt N β x) k Y * mixed β k (1 : Probe N) 0 x := by
  have a := Mirror.Perturb.nonzero N k g
  rw [mixed_tilt,plain_tilt,expectation,← mul_div_assoc,← mul_assoc,div_mul_cancel₀ _ a]

#print axioms tilted
#print axioms mixed_tilt
#print axioms plain_tilt
#print axioms tilted_reading
#print axioms tilted_product

end Seam

end YMCS.Marked.FiniteLevel.Flow
