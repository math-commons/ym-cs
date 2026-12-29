import SingleActive

/-!
# Subtract the actual signed mean in a reflected square
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical
namespace YMCS.Marked.InfiniteBox.FiniteRead.Fusion
open MeasureTheory
open Torus Torus.Rigid Torus.Bridge Cyclic
open Half Reversal Bridge.Plane LinkRP
open XJ XJ.Match XJ.Match.Cross.Gram.Board
open LengthChange (Port rect test count side mass square change)
open XJ.Match.Cross.Gram Shell.Unpaired
open Chart (dim)
open Padding
open BoxControl (full unit cut fine arm band length priceAt)
open ThermalBound (Scalar)
open Five Five.Exterior
open scoped InnerProductSpace ComplexConjugate ComplexOrder
variable {N : Shape} {a b c d r s t l n m : ℕ} {H K J ε : ℝ}
    {T R : Finset Vertex} {w : Mesh 1} {p : Fin m → Label} {x : Fin m → Site N}
variable {P : Plan m} {Z₀ : Period → ℝ} {α C : ℝ}

variable {F G : Field N → ℂ} {β : ℝ} {k : ℤ}
variable {ι : Type} {U : Filter ι} {A : ι → Plan m} {D : ι → ℝ}

lemma integ (β : ℝ) (k : ℤ) (f : Continuous F) :
    Integrable (fun U => density β k U * F U) (prior N) :=
  ((density_continuous β k).mul f).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

lemma mean_sub (v : 0 ≤ β) (k : ℤ) (f : Continuous F) (z : ℂ) :
    expectation β k (fun U => F U-z) = expectation β k F - z := by
  refine Eq.trans ?_ (congrArg (expectation β k F - ·) (normalized (N:=N) v k z))
  unfold expectation
  simp only [mul_sub,integral_sub (integ β k f) (integ β k (show Continuous (fun _ : Field N => z) from continuous_const)),sub_div]

theorem subtract (v : 0 ≤ β) (k : ℤ) (f : Continuous F) :
    (innerRP β k (fun U => F U-expectation β k F) (fun U => F U-expectation β k F)).re =
      (innerRP β k F F).re - ‖expectation β k F‖^2 := by
  have nz : Z N β k ≠ 0 := by
    intro h
    have q := (strict_trace N v k).2
    simp [h] at q
  let G : Field N → ℂ := fun U => conj (F (reflectField U))
  have g : Continuous G := continuous_star.comp (f.comp Shell.LocalPhase.reflect_cont)
  have a := Shell.LocalPhase.subtract_mean nz rfl (integ β k f) (integ β k g)
    (integ β k (f.mul g))
  have y : expectation β k G = conj (expectation β k F) :=
    Shell.LocalPhase.reflect_expect β k f.measurable
  rw [y,Complex.mul_conj,Complex.normSq_eq_norm_sq] at a
  simp only [innerRP,map_sub]
  exact (congrArg Complex.re a).trans (by rw [Complex.sub_re,Complex.ofReal_re])

#print axioms integ
#print axioms mean_sub
#print axioms subtract

end YMCS.Marked.InfiniteBox.FiniteRead.Fusion
