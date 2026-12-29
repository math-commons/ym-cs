import SeamReal
/-!
# Real tests inside a complex Wilson reading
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

open Torus.WilsonLoop.Time

def lift : Test N →ₐ[ℝ] Probe N where
  toFun F := ⟨fun U => F U,Complex.continuous_ofReal.comp F.continuous⟩
  map_zero' := by ext; simp
  map_one' := by ext; simp
  map_add' := by intros; ext; simp
  map_mul' := by intros; ext; simp
  commutes' a := by ext; simp

def probe (β : ℝ) (k : ℤ) (Y : Probe N) : Test N →ₗ[ℝ] ℂ :=
  ((Ribbon.mean β k).restrictScalars ℝ).comp
    ((LinearMap.mulLeft ℝ Y).comp lift.toLinearMap)

lemma probe_apply (β : ℝ) (k : ℤ) (Y : Probe N) (F : Test N) :
    probe β k Y F = expectation β k (fun U => Y U * ↑(F U)) := rfl

lemma plain (β : ℝ) (k : ℤ) (F : Test N) :
    probe β k 1 F = expectation β k (fun U => ↑(F U)) := by
  simp [probe_apply]

lemma unit (k : ℤ) (Y : Probe N) : probe β k Y 1 = expectation β k Y := by
  simp [probe_apply]

lemma norm_smul (β : ℝ) (k : ℤ) (Y : Probe N) (F : Test N) (r : ℝ) :
    ‖probe β k Y (r • F)‖ = |r| * ‖probe β k Y F‖ := by
  rw [map_smul,_root_.norm_smul,Real.norm_eq_abs]

def mirror (c : SiteCut.Cut N) : Test N →ₐ[ℝ] Test N :=
  ContinuousMap.compRightAlgHom ℝ ℝ ⟨c.mirror,c.mirror_cont⟩

lemma mirror_apply (c : SiteCut.Cut N) (F : Test N) (U : Torus.Field N) :
    mirror c F U = F (c.mirror U) := rfl

lemma face (β : ℝ) (Y : Probe N) (F : Test N) :
    Continuous (fun U => (Torus.gauge β U:ℂ) * (Y U * ↑(F U))) :=
  (Complex.continuous_ofReal.comp (gauge_continuous β)).mul
    (Y.continuous.mul (Complex.continuous_ofReal.comp F.continuous))

theorem unnormalized (b : 0 ≤ β) (k : ℤ) (Y : Probe N) (F : Test N) :
    integralC k (fun U => (Torus.gauge β U:ℂ) * (Y U * ↑(F U))) =
      Z N β k * probe β k Y F := by
  rw [probe_apply,expectation,integralC]
  have e : (∫ U, determinant k U * ((Torus.gauge β U:ℂ) * (Y U * ↑(F U))) ∂prior N) =
      ∫ U, density β k U * (Y U * ↑(F U)) ∂prior N := by
    refine integral_congr_ae (ae_of_all _ fun U => ?_)
    simp only [density]
    ring
  rw [e]
  exact (mul_div_cancel₀ _ (Mirror.Perturb.nonzero N k b)).symm

#print axioms probe_apply
#print axioms plain
#print axioms unit
#print axioms norm_smul
#print axioms mirror_apply
#print axioms unnormalized

end Seam

end YMCS.Marked.FiniteLevel.Flow
