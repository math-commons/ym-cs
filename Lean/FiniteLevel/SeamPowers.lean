import SeamCompact
/-!
# All signed centered mixed moments vanish uniformly on one spatial slice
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

theorem powers (q : Family lmt W b L) (k : ℤ) (i : Axis) (o : 0 < d) (a : 0 < δ) :
    ∀ᶠ j in lmt, ∀ F : Layer (W j) i,
      ‖expectation (b j) k (fun U => F.fn U * source k (b j) U ^ d)‖ < δ := by
  obtain ⟨t,p,g⟩ := Physical.choice a o
  filter_upwards [q.parity,compact q k i p.le one_pos] with j h u F
  change ‖expectation (b j) k (fun U => spatial F U * source k (b j) U ^ d)‖ < δ
  rw [← mixed_power]
  refine lt_of_le_of_lt (Mirror.Perturb.cauchy p d
    (fun z _ => (differential _ _ _ 0 z).differentiableAt) ?_) g
  intro z v
  have y := (norm_sub_norm_le _ _).trans_lt (u F z v)
  linarith only [y,spatial_norm h (b j) k F]

theorem powers_limit (q : Family lmt W b L) (k : ℤ) (o : 0 < d)
    (F : ∀ j, Layer (W j) i) :
    Tendsto (fun j => expectation (b j) k
      (fun U => (F j).fn U * source k (b j) U ^ d)) lmt (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun δ e => ?_
  filter_upwards [powers q k i o e] with j u
  rw [dist_zero_right]
  exact u (F j)

theorem tilt_ratio (q : Family lmt W b L) (k : ℤ) (i : Axis) (p : 0 ≤ C) (a : 0 < δ) :
    ∀ᶠ j in lmt, ∀ F : Layer (W j) i, ∀ z : ℂ, ‖z‖ ≤ C →
      ‖mixed (b j) k (spatial F) 0 z / mixed (b j) k (1 : Probe (W j)) 0 z -
        expectation (b j) k F.fn‖ < δ := by
  have g : 0 < δ/4 := by positivity
  filter_upwards [q.parity,compact q k i p g,q.transform k C (lt_min g
    (by norm_num : (0:ℝ)<1/2))] with j e u h F z r
  simp only [← mixed_one] at h
  let t := mixed (b j) k (1 : Probe (W j)) 0 z
  let y := expectation (b j) k F.fn
  let x := mixed (b j) k (spatial F) 0 z
  have w : ‖t-1‖ < min (δ/4) (1/2) := h z r
  have v := (norm_sub_norm_le 1 t).trans_lt ((norm_sub_rev _ _).trans_lt w)
  rw [norm_one] at v
  have f : 1/2 < ‖t‖ := by linarith only [(lt_min_iff.mp v).2]
  have d : 0 < ‖t‖ := by linarith
  have l : ‖y*(t-1)‖ < δ/4 := by
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (spatial_norm e _ k F)).trans_lt
      (lt_min_iff.mp w).1
  change ‖x / t - y‖ < δ
  rw [div_sub' (norm_pos_iff.mp d),norm_div,div_lt_iff₀ d]
  have m := (norm_sub_le (x-y) (y*(t-1))).trans_lt (add_lt_add (u F z r) l)
  rw [show x-y-y*(t-1) = x-t*y by ring] at m
  linarith only [m,mul_lt_mul_of_pos_left f a]

#print axioms powers
#print axioms powers_limit
#print axioms tilt_ratio

end Seam

end YMCS.Marked.FiniteLevel.Flow
