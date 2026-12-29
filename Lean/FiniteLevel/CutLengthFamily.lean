import CutLengthCenter
/-!
# From log cumulants to a centered generating function on every compact set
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
namespace Halving
variable {B t : ℝ} {z : ℂ} {d : ℕ}
variable {I : Type} {lmt : Filter I} {W : I → Shape} {b : I → ℝ}

structure Regime (lmt : Filter I) (W : I → Shape) (k : ℤ) (b : I → ℝ) : Prop where
  prepaid : ∀ᶠ i in lmt, ready (W i) (b i)
  large : Tendsto (fun i => BulkFree.volume (W i)) lmt atTop
  concentrate : ∀ d : ℕ, 2 ≤ d → ∀ δ : ℝ, 0 < δ → ∀ᶠ i in lmt, scaled (W i) k (b i) d < δ

variable (q : Regime lmt W k b)
include q

theorem Regime.index_limit (c : ℝ) (a : 2 ≤ d) :
    Tendsto (fun i => indexAt (W i) k (b i) c d) lmt (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε e => ?_
  have p : 0 < (96 * exp c)^d * d.factorial := by positivity
  filter_upwards [q.prepaid,q.concentrate d a _ (mul_pos e p)] with i u v
  rw [dist_zero_right,scale_eq _ _ (by linarith only [u.2.1]),div_lt_iff₀ p]
  exact v

theorem Regime.near (p : Prices 1 D) (e : 0 < δ) :
    ∀ᶠ i in lmt, ∀ z : ℂ, ‖z‖ ≤ 1/2 → ‖discrepancy (W i) k (b i) (Mirror.fee k D) z‖ < δ := by
  have h := Micro.remainder (F:=fun i => Micro.jump (W i) k (b i))
    (A:=fun i => widthAt (W i) (b i) (Mirror.fee k D))
    (q.prepaid.mono fun _ r => regular r p k) (fun _ a => q.index_limit _ a)
    (lt_min one_pos (half_pos e))
  filter_upwards [q.prepaid,h] with i r t z v
  rw [log_form r p k (by linarith)]
  have a := lt_min_iff.mp (t z v)
  exact (Complex.norm_exp_sub_one_le a.1.le).trans_lt (by linarith only [a.2])

theorem Regime.compact (p : Prices 1 D) (a : 1 ≤ t) (e : 0 < δ) :
    ∀ᶠ i in lmt, ∀ z : ℂ, ‖z‖ ≤ t → ‖discrepancy (W i) k (b i) (Mirror.fee k D) z‖ < δ := by
  refine Micro.expand (fun i => smooth (W i) k (b i) _) (fun _ u => q.near p u) a
    (C:=exp ((2*t)/4) * exp (2*(2*t)) + 1) ?_ e
  filter_upwards [q.prepaid,q.large.eventually (eventually_ge_atTop (2*t))] with i r h z g
  exact outer r p k (by linarith) h g

#print axioms Regime.index_limit
#print axioms Regime.near
#print axioms Regime.compact

end Halving

end YMCS.Marked.FiniteLevel.Flow
