import ShellFourier
/-!
# Exact Fourier averages of signed insertions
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
open Mirror.Perturb Halving
namespace Physical
variable {I : Type} {lmt : Filter I} {W U : I → Shape} {b g : I → ℝ} {L H : Period}
variable {t : ℝ} {z : ℂ} {d : ℕ}

namespace EnergyShell
open scoped FourierTransform SchwartzMap
variable {i : Axis} {a h : ℝ} {ψ : 𝓢(ℝ, ℂ)}
variable {X : Torus.Field N → ℝ}

def char (β : ℝ) (k : ℤ) (Y : Seam.Probe N) (X : Torus.Field N → ℝ) (t : ℝ) :=
  expectation β k (fun U => Y U * oscillate t (X U))

lemma integrate_left (β : ℝ) (k : ℤ) (Y : Seam.Probe N) (X : Torus.Field N → ℝ)
    (ψ : 𝓢(ℝ, ℂ)) (U : Torus.Field N) :
    (∫ t, joint N β k Y X ψ U t) = density β k U * (Y U * ψ (X U)) := by
  simp only [joint,mul_assoc,integral_const_mul,← invert]

lemma integrate_right (β : ℝ) (k : ℤ) (Y : Seam.Probe N) (X : Torus.Field N → ℝ)
    (ψ : 𝓢(ℝ, ℂ)) (t : ℝ) :
    (∫ U, joint N β k Y X ψ U t ∂prior N) / Torus.Z N β k =
      char β k Y X t * weight ψ t := by
  simp only [char,expectation,joint,integral_mul_const,div_mul_eq_mul_div]

theorem char_integrable (β : ℝ) (k : ℤ) (Y : Seam.Probe N)
    (a : Continuous X) (ψ : 𝓢(ℝ, ℂ)) :
    Integrable (fun t => char β k Y X t * weight ψ t) := by
  simp_rw [← integrate_right]
  exact (joint_integrable β k Y a ψ).integral_prod_right.div_const _

theorem smear (β : ℝ) (k : ℤ) (Y : Seam.Probe N)
    (a : Continuous X) (ψ : 𝓢(ℝ, ℂ)) :
    expectation β k (fun U => Y U * ψ (X U)) = ∫ t, char β k Y X t * weight ψ t := by
  simp_rw [← integrate_right]
  rw [integral_div,← integral_integral_swap (joint_integrable β k Y a ψ)]
  simp_rw [integrate_left]
  rfl

theorem centered (β : ℝ) (k : ℤ) (Y : Seam.Probe N) (t : ℝ) :
    char β k Y (centeredEnergy k β) t = Seam.mixed β k Y 0 (freq t) := by
  rw [Seam.mixed_value]
  rfl

#print axioms integrate_left
#print axioms integrate_right
#print axioms char_integrable
#print axioms smear
#print axioms centered
end EnergyShell
end Physical
end YMCS.Marked.FiniteLevel.Flow
