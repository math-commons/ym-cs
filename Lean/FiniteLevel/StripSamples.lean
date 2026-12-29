import StripTilts
/-!
# Control on the real axis and local complex boundedness for histories
-/
set_option autoImplicit false
noncomputable section
open MeasureTheory Finset Matrix Filter
open scoped Topology ComplexConjugate Classical ComplexOrder MatrixOrder
namespace YMCS.Marked.FiniteLevel.Flow.Strips
open Torus Torus.Rigid Torus.Bridge
open WilsonSlice TimeCycle Plane Strip
open Torus.Vacuum.Forest.Coupling
open Chart (dim height)
open LengthChange
variable {N : Shape} {a b j r s l n m t : ℕ} {β : ℝ} {k : ℤ}
variable {I J S R : Type} [Fintype I] [Fintype J] [Fintype S] [Fintype R]
variable {F : AllMat (Row N) → Mat J} {p : 0 ≤ β} {h : Amplifies (fun z => z^l) F}
open FiveBox FiveBox.SiteCut FiveBox.LocalDet Torus.Vacuum.Forest
open Physical
variable {C D c δ : ℝ}
open Torus.ObservationGrid
variable {ι : Type} {lmt : Filter ι} {W M : ι → Shape} {b₀ : ι → ℝ} {L H K : Period}
variable {a₀ a₁ u v : ι → ℕ} {x : ℝ}
open Seam (tilt velocity mixed residual attenuation)

theorem samples (q : Family lmt W b₀ L) (k : ℤ) (m : ℕ) (p : 0 ≤ C) (a : 0 < δ) :
    ∀ᶠ i in lmt, ∀ x : ℝ, |x| ≤ C → ∀ A : Packets (W i) m,
      ‖residual (b₀ i) k (Seam.witness A.val) x‖ < δ := by
  have u : 0 < C+1 := by linarith
  filter_upwards [stable q k m p (div_pos (half_pos a) u),q.transform k C (half_pos a),q.good,
    q.large.eventually (eventually_ge_atTop (2*C))] with i h g y w x v A
  have t := (Seam.tilt_bounds y.2.pos w v).1
  have z := g x (by rwa [Complex.norm_real,Real.norm_eq_abs])
  rw [Seam.residual,Seam.tilted_product _ _ t.le,Seam.mixed_one]
  let Y := Seam.witness A.val
  set D := expectation (tilt (W i) (b₀ i) x) k Y
  set T := generating k (b₀ i) (source (N:=W i) k (b₀ i)) 0 x
  have b' : ‖D * (T-1)‖ < δ/2 := by
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _)
      (Layer.expectation_bound y.1 _ k A.val)).trans_lt z
  have v' : ‖D - expectation (b₀ i) k Y‖ < δ/2 := by
    have r := h x 0 v (by simpa using p) A
    rw [show tilt (W i) (b₀ i) 0 = b₀ i by simp [tilt],sub_zero] at r
    exact r.trans_lt ((mul_lt_mul_of_pos_left (by linarith : |x| < C+1)
      (div_pos (half_pos a) u)).trans_eq (div_mul_cancel₀ _ u.ne'))
  change ‖D*T - expectation (b₀ i) k Y‖ < δ
  rw [show D*T - expectation (b₀ i) k Y = D * (T-1) + (D - expectation (b₀ i) k Y) by ring]
  exact (norm_add_le _ _).trans_lt ((add_lt_add b' v').trans_eq (add_halves δ))

lemma disk (u : Halving.ready N β) (p : Prices 1 D) (k : ℤ)
    (hr : 0 < x) (a : 2*x ≤ Physical.V N) (A : History N) :
    Micro.Disk (attenuation β k (Seam.witness A) (Real.exp (30*x*Real.exp (Mirror.fee k D)))) x := by
  refine ⟨hr,fun z _ => ?_,fun z h => ?_⟩
  · exact ((Seam.differential β k (Seam.witness A) 0 z).differentiableAt.sub_const _).div_const _
  rw [attenuation,Seam.residual,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),
    div_le_iff₀ (Real.exp_pos _)]
  have y := Seam.entire_bound u.1 u.2.1 p (Mirror.fund p k u.2.2) hr a h A
  have v : ‖expectation β k (Seam.witness A)‖ ≤ 1 := Layer.expectation_bound u.1 β k A
  have g : 1 ≤ Real.exp (30*x*Real.exp (Mirror.fee k D)) := Real.one_le_exp_iff.mpr (by positivity)
  refine (norm_sub_le _ _).trans ?_
  linarith only [y,v,g]

#print axioms samples
#print axioms disk

end YMCS.Marked.FiniteLevel.Flow.Strips
