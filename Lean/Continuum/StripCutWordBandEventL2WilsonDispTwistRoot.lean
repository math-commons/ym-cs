import StripCutWordBandEventL2WilsonDispMovePhysical
/-! The quaternion midpoint between the identity and a point in a trace neighborhood is its positive square root. -/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology
namespace YMCS.Five
open Torus Torus.ShortTrace
namespace Exterior
variable {p r j n : ℕ} {δ ε C t x y R : ℝ} {F : Box}

open LimitRank
namespace Strip
variable {M z s b K : ℝ} {f : ℝ → ℝ} {X : ℕ → ℝ}

namespace Cutoff
variable {W : ℕ → ℕ → ℝ} {φ ψ : ℕ → ℕ} {a : ℝ} {u v : ℕ → ℝ} {μ h : ℝ} {Y : ℕ → ℝ}
namespace Words
open Mixed
namespace Band
open YMCS.StripPrice.Cut (Mat)
open Bridge.Chart
open MeasureTheory
open scoped Classical ComplexOrder ComplexConjugate MatrixOrder
variable {H : Panel} {m n s d : ℕ} {η κ : ℝ}
namespace Event
open Bridge WilsonSlice Bridge.Plane YMCS.Torus.Bridge.Strip
open Vacuum.Forest.Coupling Vacuum.Comparison
open MeasureTheory.SignedMeasure
variable {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y] {ν : SignedMeasure X}
namespace Density
variable {ρ : Measure X} {w g : X → ℝ} {c : ℝ}
namespace Wilson
open Vacuum Vacuum.Slice.Continuation
variable {N : Shape} {ρ : Measure X} {c : ℝ}
namespace Dispersion
variable {J I : Type} [Fintype J]
namespace Twist
open Rectangle Function
variable {β : ℝ}
def nearId := {A : SU | 1/2 < halfTrace A}

lemma near_open : IsOpen nearId := isOpen_lt continuous_const continuous_half

lemma near_mass : 0 < Torus.haar.real nearId :=
  ENNReal.toReal_pos (near_open.measure_pos Torus.haar ⟨1,by
    change 1/2 < halfTrace 1
    rw [half_one]
    norm_num⟩).ne' (measure_ne_top _ _)

theorem halve {Q : SU} (p : Q ∈ nearId) :
    ∃ H : SU, H^2 = Q ∧ 0 < halfTrace H ∧ 2*halfTrace H^2 = 1+halfTrace Q := by
  change 1/2 < halfTrace Q at p
  let U : Fin 2 → SU := ![1,Q]
  obtain ⟨k,s,H,e⟩ := factor U
  have m := forward e 1 1
  simp [mean,Fin.sum_univ_two,U,half_one] at m
  have b : 0 < k * halfTrace H := by linarith only [m,p]
  have x := pos_of_mul_pos_right b s
  have y : k ≠ 0 := left_ne_zero_of_mul b.ne'
  have f := forward e 1 H⁻¹
  have g := backward e Q H⁻¹
  simp [mean,Fin.sum_univ_two,U,half_one] at f g
  have j : Q * H⁻¹ * H⁻¹ = 1 := by
    apply trace_rigid
    apply mul_left_cancel₀ y
    linarith only [f,g]
  have u : H^2 = Q := by
    calc
      _ = (Q * H⁻¹ * H⁻¹) * H^2 := by rw [j,one_mul]
      _ = Q := by group
  refine ⟨H,u,x,?_⟩
  have t := trace_pair H H
  rw [inv_mul_cancel,half_one,← sq,u] at t
  linarith only [t]

end Twist

end Dispersion

end Wilson

end Density

end Event

end Band

end Words

end Cutoff

end Strip

end Exterior
end YMCS.Five
end
