import WOffsetBalance
/-! Lipschitz time and local Hölder space estimates for actual unequal square pairs, down to one lattice step. -/
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Filter Finset
open scoped Classical Topology ComplexConjugate ComplexOrder
namespace YMCS.Torus.WilsonLoop.Time.Separation
open LatticePaths Vacuum Bridge YMCS.Marked.FiniteLevel.FiveBox SiteCut YMCS.Marked
open Marked.Ball.Selection Marked.Ball.Slot.PairSum
open Profile
variable {N : Shape} {β : ℝ} {k r n a b : ℕ}

variable {R h d u : ℤ} {c θ : ℝ} {P : StripFrame}
    (A : Priced N β k a θ) (B : Priced N β k b θ)
    (t : TimeRoom N R u) (p : 0 < c) (price : c * (N 2).val ≤ (R:ℝ))
    (v : Plane.Base N) (small : |h| ≤ R)

include A B t p price small in
theorem time_lipschitz :
    ‖StripFrame.read β k a b v u - StripFrame.read β k a b v (u+h)‖ ≤
      4*modulus θ c * (|(h:ℝ)| / R) := by
  by_cases e : h = 0
  · simp [e]
  obtain ⟨n,g,i,w⟩ := reflect_steps (abs_pos.mpr e) small
  refine (time_motion A B t p price v g i).trans ?_
  have b := mul_le_mul_of_nonneg_left w (modulus_pos (θ:=θ) p).le
  simp only [div_eq_mul_inv] at b ⊢
  linarith only [b]

include A B t p price small in
theorem spatial_holder (z : 0 ≤ θ) (lt : θ < 1)
    (gap : StripFrame.Room P N a b R d) :
    ‖StripFrame.read β k a b (P.offset v (d+h)) u -
      StripFrame.read β k a b (P.offset v d) u‖ ≤
      holderCost θ c * (|(h:ℝ)| / R) ^ exponent θ := by
  by_cases e : h = 0
  · have k : 0 < exponent θ := by unfold exponent;positivity
    simp [e,Real.zero_rpow k.ne']
  obtain ⟨L,l,i,w⟩ := reflect_steps (abs_pos.mpr e) small
  have g : 0 < |(h:ℝ)| := by exact_mod_cast abs_pos.mpr e
  have q : |(h:ℝ)| ≤ R := by exact_mod_cast small
  have r := g.trans_le q
  obtain ⟨n,y,o⟩ := optimize z lt p (div_pos g r) ((div_le_one r).mpr q) w
  exact (space_motion A B lt t gap p price v y l i).trans o

#print axioms time_lipschitz
#print axioms spatial_holder

end YMCS.Torus.WilsonLoop.Time.Separation
