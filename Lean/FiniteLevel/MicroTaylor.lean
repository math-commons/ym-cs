import SourcePartition
import FlowFinite
import Mathlib.Analysis.Complex.TaylorSeries
/-!
# Uniform estimates for the rescaled Taylor series of a bounded logarithm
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
open Mirror.Perturb
namespace Micro
variable {z : ℂ} {f : ℂ → ℂ} {R t : ℝ}

structure Disk (f : ℂ → ℂ) (R : ℝ) : Prop where
  pos : 0 < R
  smooth : ∀ z, ‖z‖ ≤ R → DifferentiableAt ℂ f z
  bounded : ∀ z, ‖z‖ ≤ R → ‖f z‖ ≤ 2

def coef (f : ℂ → ℂ) (R : ℝ) (m : ℕ) :=
  (R:ℂ)^m * iteratedDeriv m f 0 / m.factorial

lemma Disk.cost (h : Disk f R) (m : ℕ) : ‖coef f R m‖ ≤ 2 := by
  have a := cauchy h.pos m h.smooth h.bounded
  have b := h.pos
  rw [coef,norm_div,norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos b,Complex.norm_natCast]
  rw [div_le_iff₀ (by positivity : 0 < (m.factorial:ℝ))]
  rw [le_div_iff₀ (by positivity : 0 < R ^ m)] at a
  linarith only [a]

lemma Disk.series (h : Disk f R) (a : ‖z‖ < 1) :
    HasSum (fun m => coef f R m * z^m) (f ((R:ℂ)*z)) := by
  have e : DifferentiableOn ℂ f (Metric.ball 0 R) := by
    intro w t
    rw [Metric.mem_ball,dist_zero_right] at t
    exact (h.smooth _ t.le).differentiableWithinAt
  have p : (R:ℂ)*z ∈ Metric.ball 0 R := by
    rw [Metric.mem_ball,dist_zero_right,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos h.pos]
    exact mul_lt_of_lt_one_right h.pos a
  apply (Complex.hasSum_taylorSeries_on_ball e p).congr_fun
  intro i
  rw [smul_eq_mul,smul_eq_mul,sub_zero,coef,mul_pow]
  ring

theorem Disk.tail (h : Disk f R) (e : ‖z‖ ≤ t) (a : t < 1) (m : ℕ) :
    ‖f ((R:ℂ)*z) - ∑ i ∈ range m, coef f R i * z^i‖ ≤ 2*t^m*(1-t)⁻¹ := by
  have b := (norm_nonneg _).trans e
  refine ((hasSum_nat_add_iff' m).mpr (h.series (e.trans_lt a))).norm_le_of_bounded
    ((hasSum_geometric_of_lt_one b a).mul_left (2*t^m)) ?_
  intro i
  rw [norm_mul,norm_pow]
  refine (mul_le_mul (h.cost _) (pow_le_pow_left₀ (norm_nonneg _) e _)
    (by positivity) (by norm_num)).trans_eq ?_
  rw [pow_add]
  ring

#print axioms Disk.cost
#print axioms Disk.series
#print axioms Disk.tail

end Micro

end YMCS.Marked.FiniteLevel.Flow
