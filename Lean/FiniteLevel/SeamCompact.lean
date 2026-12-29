import SeamSamples
/-!
# Uniform convergence on every compact complex source set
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

lemma tiny (q : Family lmt W b L) (p : Prices 1 D) (k : ℤ) (hr : 0 < r)
    (F : ∀ j, Layer (W j) i) :
    Micro.Vanishing lmt
      (fun j => attenuation (b j) k (spatial (F j)) (exp (30*r*exp (Mirror.fee k D))))
      (fun _ => r) := by
  refine ⟨?_,fun t a v δ e => ?_⟩
  · filter_upwards [q.prepaid,q.large.eventually (eventually_ge_atTop (2*r))]
      with j u y using analytic_disk u p k hr y (F j)
  let B := exp (30*r*exp (Mirror.fee k D))
  have w : 0 < B := exp_pos _
  have y : |r*t| ≤ r := by rw [abs_of_pos (mul_pos hr a)]; nlinarith
  filter_upwards [real_samples q k i hr.le (mul_pos e w)] with j h
  refine ⟨t,by rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos a],?_⟩
  change ‖attenuation (b j) k (spatial (F j)) B ((r:ℂ)*t)‖ < δ
  rw [attenuation,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos w,div_lt_iff₀ w,
    ← Complex.ofReal_mul]
  exact h (r*t) y (F j)

theorem compact_for (q : Family lmt W b L) (k : ℤ) (p : 0 ≤ C) (a : 0 < δ)
    (F : ∀ j, Layer (W j) i) :
    ∀ᶠ j in lmt, ∀ z : ℂ, ‖z‖ ≤ C → ‖residual (b j) k (spatial (F j)) z‖ < δ := by
  obtain ⟨D,d⟩ := prices (by norm_num : (0:ℝ) < 1)
  let r := 2*C+1
  have hr : 0 < r := by unfold r; positivity
  let B := exp (30*r*exp (Mirror.fee k D))
  have w : 0 < B := exp_pos _
  filter_upwards [(tiny q d k hr F).interior (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num) (div_pos a w)] with j h z u
  have v : ‖attenuation (b j) k (spatial (F j)) B z‖ < δ / B :=
    h z (u.trans (by unfold r; linarith))
  rwa [attenuation,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos w,
    div_lt_div_iff_of_pos_right w] at v

def blank (N : Shape) (i : Axis) : Layer N i :=
  ⟨0,fun _ => 0,continuous_const,by simp,by simp⟩

theorem compact (q : Family lmt W b L) (k : ℤ) (i : Axis) (p : 0 ≤ C) (a : 0 < δ) :
    ∀ᶠ j in lmt, ∀ F : Layer (W j) i, ∀ z : ℂ, ‖z‖ ≤ C →
      ‖mixed (b j) k (spatial F) 0 z - expectation (b j) k F.fn‖ < δ :=
  uniformize (fun j => ⟨blank (W j) i⟩) (compact_for q k p a)

#print axioms tiny
#print axioms compact_for
#print axioms compact

end Seam

end YMCS.Marked.FiniteLevel.Flow
