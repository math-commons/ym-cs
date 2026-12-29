import CurlHarmonic
/-!
# The unique real even Green function of the lattice Laplacian
-/
set_option autoImplicit false
noncomputable section
open Filter Real MeasureTheory Finset
open scoped Topology Classical ComplexConjugate
namespace YMCS.Marked.FiniteLevel.MixedUV.Axial.Fourier
open FiveBox
open FiveBox.Momentum (angle)
variable {N n i j m k : ℕ} {s : ℝ}

open ProbabilityTheory
open scoped RealInnerProductSpace
variable {v w : Rows} {c d : Color} {t u : ℕ}

open Torus
variable {L : ℕ+}

variable {a b : Axis} {x : Point L}

variable {y : Point L} {r : Grid L}

theorem green_unique {f : Point L → ℂ}
    (h : ∀ x, laplace f x = (if x = 0 then 1 else 0) - 1/(L:ℂ)^3)
    (g : ∑ x, f x = 0) : f = propagator := by
  have e : ∀ x, laplace (fun z => f z - propagator z) x = 0 := by
    intro x
    rw [← sub_self ((if x = 0 then 1 else 0) - 1/(L:ℂ)^3),← h x]
    have c : laplace f x = laplace propagator x := (h x).trans (laplace_green x).symm
    conv_rhs => rhs; rw [c]
    rw [laplace,laplace,laplace,← sum_sub_distrib]
    exact sum_congr rfl fun _ _ => by ring
  have t := harmonic e (by rw [sum_sub_distrib,g,green_sum,sub_zero])
  exact funext fun x => sub_eq_zero.mp (t x)

lemma green_conj (x : Point L) : conj (propagator x) = propagator x := by
  suffices (fun z : Point L => conj (propagator z)) = propagator from congrFun this x
  apply green_unique
  · intro z
    have e := congrArg (starRingEnd ℂ) (laplace_green z)
    simp only [laplace,map_sum,map_sub,map_mul,map_div₀,map_pow,map_natCast,map_one,
      conj_two,apply_ite (starRingEnd ℂ),map_zero] at e
    exact e
  rw [← map_sum,green_sum,map_zero]

theorem green_even (x : Point L) : propagator (-x) = propagator x :=
  (green_symm x).trans (green_conj x)

def scalar (x : Point L) := (propagator x).re

lemma scalar_real (x : Point L) : (scalar x:ℂ) = propagator x := by
  have h := Complex.add_conj (propagator x)
  rw [green_conj] at h
  push_cast at h
  unfold scalar
  linear_combination -h / 2

#print axioms green_unique
#print axioms green_conj
#print axioms green_even
#print axioms scalar_real

end YMCS.Marked.FiniteLevel.MixedUV.Axial.Fourier
