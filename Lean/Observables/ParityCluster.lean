import JetCluster
import MobileTerminal
import ParitySurvival
/-!
# The nonlinear high-order remainder for the signed level-one integral

For the initial law the field is exactly the product of the two
reference-subtracted clovers, each in units of d³. This costs one
division by d when passing to the d⁵-scaled imaginary part.
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology
namespace YMCS.Torus.ParityClover.Grid
open YMCS.Marked YMCS.Marked.XJ.Match.Compatible
open YMCS.Marked.XJ.Match.Compatible.Cluster
open Vacuum.Comparison
variable {L g : ℝ} (m : ℕ+) (j : ℕ) (hL : 0 < L)

def clusterSample (g : ℝ) : Cluster.Sample :=
  let o := obs m j hL
  let d := distance L (fraction m)
  let β := beta g o.grid.a
  ⟨o.grid.sides, Laws.start o.grid.sides β 1, fun U =>
    ∏ i, (d:ℂ)^3 * Q o.grid.a β 1 o.grid.ref (labels diagonal shear i) (o.node i) U⟩

lemma initial_value (hg : 0 < g) :
    (clusterSample m j hL g).read.im = distance L (fraction m) * scaled m j g hL := by
  let o := obs m j hL
  let d := distance L (fraction m)
  let b := beta g o.grid.a
  have e : (clusterSample m j hL g).read =
      ((d^6:ℝ):ℂ) * moment o.grid.a b 1 o.grid.ref (labels diagonal shear) o.node := by
    unfold Cluster.Sample.read clusterSample
    dsimp only
    rw [YMCS.Marked.XJ.Match.Cross.Gram.Board.Mobile.initial_probe]
    change expectation b 1 (fun U => ∏ i,
      (d:ℂ)^3 * Q o.grid.a b 1 o.grid.ref (labels diagonal shear i) (o.node i) U) = _
    simp only [prod_mul_distrib,prod_const,card_univ,Fintype.card_fin,← pow_mul,
      show 3*2=(6:ℕ) by decide,Complex.ofReal_pow]
    rw [moment,expectation,expectation,← mul_div_assoc,← integral_const_mul]
    simp only [mul_left_comm]
  rw [e,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero,level_one_integral _ (beta_pos hg o).le]
  change d^6 * (numerator g o / scale g o) = d * (d^5 * (numerator g o / scale g o))
  ring

def running {L : ℝ} (g : ℝ) := distance L (fraction m) * (g/4)

def highPrice (p : Controls) (g d : ℝ) := p.high*(g/4)^2*d + p.rough*(g/4)^3*d^2

variable {p : Controls}

/-- An admissible multiscale history for the actual level-one clover pair. -/
abbrev CloverRun (p : Controls) (g : ℝ) :=
  Cluster.History 1 p (running (L:=L) m g) (clusterSample m j hL g)

theorem cluster_error (hg : 0 < g) (h : CloverRun m j hL p g) :
    ∃ H D : Fin (h.n+1) → ℕ → ℂ, (∀ i, (h.A i).Common (D i) (H i)) ∧
      |scaled m j g hL - (∑ i, (H i 6 + D i 8)).im / distance L (fraction m)| ≤
        highPrice p g (distance L (fraction m)) := by
  have hd := (geom m hL).distance_pos
  have hz : 0 < running (L:=L) m g := mul_pos hd (by positivity)
  obtain ⟨D,H,c,b⟩ := h.quadratic hz
  refine ⟨H,D,c,?_⟩
  have a := (Complex.abs_im_le_norm _).trans b
  rw [Complex.sub_im,initial_value m j hL hg] at a
  rw [show scaled m j g hL - (∑ i, (H i 6 + D i 8)).im / distance L (fraction m) =
    (distance L (fraction m) * scaled m j g hL - (∑ i, (H i 6 + D i 8)).im) /
      distance L (fraction m) by rw [sub_div,mul_div_cancel_left₀ _ hd.ne']]
  rw [abs_div,abs_of_pos hd,div_le_iff₀ hd]
  exact a.trans_eq (by unfold running highPrice; ring)

#print axioms initial_value
#print axioms cluster_error
end YMCS.Torus.ParityClover.Grid
end
