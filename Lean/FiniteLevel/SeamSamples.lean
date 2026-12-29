import SeamEntire
/-!
# Uniform real samples and bounded holomorphic differences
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

lemma spatial_norm (d : EvenBox N) (β : ℝ) (k : ℤ) (F : Layer N i) :
    ‖expectation β k F.fn‖ ≤ 1 := by
  change ‖expectation β k (spatial F)‖ ≤ _
  rw [singleton_eq]
  exact Layer.expectation_bound d β k [F]

def residual (β : ℝ) (k : ℤ) (Y : Probe N) (z : ℂ) :=
  mixed β k Y 0 z - expectation β k Y

theorem real_samples (q : Family lmt W b L) (k : ℤ) (i : Axis) (p : 0 ≤ C) (a : 0 < δ) :
    ∀ᶠ j in lmt, ∀ x : ℝ, |x| ≤ C → ∀ F : Layer (W j) i,
      ‖residual (b j) k (spatial F) x‖ < δ := by
  filter_upwards [displacement q k i p (half_pos a),q.transform k C (half_pos a),q.good,
    q.large.eventually (eventually_ge_atTop (2*C))] with j h g y u x v F
  have t := (tilt_bounds y.2.pos u v).1
  have z := g x (by rwa [Complex.norm_real,Real.norm_eq_abs])
  rw [residual,tilted_product _ _ t.le,mixed_one]
  set D := expectation (tilt (W j) (b j) x) k (spatial F)
  set T := generating k (b j) (source (N:=W j) k (b j)) 0 x
  have b' : ‖D * (T-1)‖ < δ/2 := by
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (spatial_norm y.1 _ k F)).trans_lt z
  rw [show D*T - expectation (b j) k (spatial F) =
    D * (T-1) + (D - expectation (b j) k (spatial F)) by ring]
  exact (norm_add_le _ _).trans_lt ((add_lt_add b' (h x v F)).trans_eq (add_halves δ))

def attenuation (β : ℝ) (k : ℤ) (Y : Probe N) (B : ℝ) (z : ℂ) :=
  residual β k Y z / (B:ℂ)

theorem analytic_disk (u : Halving.ready N β) (p : Prices 1 D) (k : ℤ)
    (hr : 0 < r) (a : 2*r ≤ V N) (F : Layer N i) :
    Micro.Disk (attenuation β k (spatial F) (exp (30*r*exp (Mirror.fee k D)))) r := by
  refine ⟨hr,fun z _ => ?_,fun z h => ?_⟩
  · exact ((differential β k (spatial F) 0 z).differentiableAt.sub_const _).div_const _
  rw [attenuation,residual,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (exp_pos _),
    div_le_iff₀ (exp_pos _)]
  have y := spatial_cost u p k hr a h F
  have v : ‖expectation β k (spatial F)‖ ≤ 1 := spatial_norm u.1 β k F
  have g : 1 ≤ exp (30*r*exp (Mirror.fee k D)) := Real.one_le_exp_iff.mpr (by positivity)
  refine (norm_sub_le _ _).trans ?_
  linarith only [y,v,g]

#print axioms spatial_norm
#print axioms real_samples
#print axioms analytic_disk

end Seam

end YMCS.Marked.FiniteLevel.Flow
