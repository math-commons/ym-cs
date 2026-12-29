import SeamLimit
/-!
# Entire mixed transforms for spatial observations and centered energy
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

def mixed (β : ℝ) (k : ℤ) (Y : Probe N) (d : ℕ) (z : ℂ) :=
  MarkedIntegral.response (prior N) (fun U => density β k U * (Y U * source k β U ^ d))
    (source k β) z / Z N β k

lemma mixed_value (β : ℝ) (k : ℤ) (Y : Probe N) (z : ℂ) :
    mixed β k Y 0 z = expectation β k (fun U => Y U * Complex.exp (z * source k β U)) := by
  simp only [mixed,MarkedIntegral.response,pow_zero,mul_one,mul_assoc,expectation]

lemma mixed_origin (β : ℝ) (k : ℤ) (Y : Probe N) (d : ℕ) :
    mixed β k Y d 0 = expectation β k (fun U => Y U * source k β U ^ d) := by
  simp [mixed,MarkedIntegral.response,expectation]

lemma mixed_one (N : Shape) (β : ℝ) (k : ℤ) (z : ℂ) :
    mixed β k (1 : Probe N) 0 z = generating k β (source (N:=N) k β) 0 z := by
  simp [mixed,generating]

lemma mixed_first (β : ℝ) (k : ℤ) (Y : Probe N) :
    mixed β k Y 1 0 = probe β k Y (total N β k) := by
  simp only [mixed_origin,pow_one]
  rfl

theorem differential (β : ℝ) (k : ℤ) (Y : Probe N) (d : ℕ) (z : ℂ) :
    HasDerivAt (mixed β k Y d) (mixed β k Y (d+1) z) z := by
  have h := source_cont N k β
  have a := (MarkedIntegral.derivative (MarkedIntegral.times
    (MarkedIntegral.times (density_integrable β k) (Physical.bound Y.continuous))
    (Physical.bound (h.pow d))) (Physical.bound h) z).div_const (Z N β k)
  simp only [Pi.pow_apply,mul_assoc,← pow_succ] at a
  exact a

theorem mixed_power (β : ℝ) (k : ℤ) (Y : Probe N) (d : ℕ) :
    iteratedDeriv d (mixed β k Y 0) 0 = expectation β k (fun U => Y U * source k β U ^ d) := by
  have y (d : ℕ) : iteratedDeriv d (mixed β k Y 0) = mixed β k Y d := by
    induction d with
    | zero => exact iteratedDeriv_zero
    | succ d ih =>
      rw [iteratedDeriv_succ,ih]
      exact funext fun z => (differential β k Y d z).deriv
  rw [y,mixed_origin]

#print axioms mixed_value
#print axioms mixed_first
#print axioms differential
#print axioms mixed_power

end Seam

end YMCS.Marked.FiniteLevel.Flow
