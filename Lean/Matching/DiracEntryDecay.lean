import ParityWilsonBubble
import FreePropagator
/-!
# Uniform exponential decay of the free Dirac inverse in the bubble formula
-/
set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical ComplexConjugate
namespace YMCS.Torus.ParityClover.Grid.Cube

open YMCS.Curvature.Block.Wilson
open YMCS.AbsoluteSeries
open YMCS.SpectralRows YMCS.SpatialCost

def InverseDecay (r K : ℝ) :=
  ∀ (N : Shape) (a b : State N),
    ‖((free N)⁻¹) a b‖ ≤ K * Real.exp (-r * dist (WilsonFree.site a) (WilsonFree.site b))

lemma actual_inverse {r K : ℝ} (d : WilsonFree.Warrant r K) (N : Shape) (x : State N) :
    ∑ y, Real.exp (r * dist (WilsonFree.site x) (WilsonFree.site y)) * ‖((free N)⁻¹) x y‖ ≤ K := by
  let p : Empty → YMCS.Ward.Path.Point N 1 := Empty.elim
  obtain ⟨V,a,_,h⟩ := d.available N p
  let φ : Matrix (State N) (State N) ℂ →+* WilsonFree.Coeff N Empty :=
    (algebraMap ℂ (WilsonFree.Series Empty)).mapMatrix
  have b : embed (Empty →₀ ℕ) (free N) * embed _ ((free N)⁻¹) = 1 := by
    change φ (free N) * φ ((free N)⁻¹) = 1
    rw [← map_mul,Matrix.mul_nonsing_inv _ (free_unit N),map_one]
  change V * embed _ (free N) = 1 at a
  have e : V = embed _ ((free N)⁻¹) := by
    calc
      _ = V * (embed _ (free N) * embed _ ((free N)⁻¹)) := by rw [b,mul_one]
      _ = _ := by rw [← mul_assoc,a,one_mul]
  have u := h x
  rw [e] at u
  simp only [embed,Matrix.map_apply,constEntry,atomCost,atZero] at u
  exact u

theorem inverse_decay : ∃ r K, 0 < r ∧ 0 < K ∧ InverseDecay r K := by
  obtain ⟨r,K,d⟩ := WilsonFree.uniform_propagator
  refine ⟨r,K,d.pos,d.bound,fun N x y => ?_⟩
  rw [neg_mul,Real.exp_neg,← div_eq_mul_inv,le_div_iff₀ (Real.exp_pos _),mul_comm]
  refine le_trans ?_ (actual_inverse d N x)
  exact single_le_sum (f:=fun z => Real.exp (r * dist (WilsonFree.site x) (WilsonFree.site z)) *
    ‖((free N)⁻¹) x z‖) (fun z _ => by positivity) (mem_univ y)

#print axioms inverse_decay

end YMCS.Torus.ParityClover.Grid.Cube
end
