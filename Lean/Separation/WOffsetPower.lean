import WOffsetCubes
/-! Integrable domination up to every finite time power below the contact threshold. -/
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Filter Finset
open scoped Classical Topology ComplexConjugate ComplexOrder
namespace YMCS.Torus.WilsonLoop.Time.Separation
open LatticePaths Vacuum Bridge YMCS.Marked.FiniteLevel.FiveBox SiteCut YMCS.Marked
open Marked.Ball.Selection Marked.Ball.Slot.PairSum
open Profile
variable {N : Shape} {β : ℝ} {k r n a b : ℕ}

open Profile.Quadrature.Reconstruction
open scoped InnerProductSpace
variable {M : ℕ → Shape} {b₀ : ℕ → ℝ} {θ α γ : ℝ} {u : ℕ → ℤ}
    {v : ∀ i, Plane.Base (M i)}

def roof (θ r t : ℝ) :=
  (80 * Real.exp θ + 2) ^ r * (t ^ (-(θ*r)) + (1-t) ^ (-(θ*r)))

variable {ρ t : ℝ}

theorem roof_integrable (p : θ*ρ < 1) : IntegrableOn (roof θ ρ) (Set.Ioo (0:ℝ) 1) := by
  have y : IntervalIntegrable (fun t : ℝ => t ^ (-(θ*ρ))) volume 0 1 :=
    intervalIntegral.intervalIntegrable_rpow' (by linarith)
  have z : IntervalIntegrable (fun t : ℝ => (1-t) ^ (-(θ*ρ))) volume 0 1 := by
    simpa using y.symm.comp_sub_left 1
  have g := (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp (y.add z)
  exact (show Integrable _ _ from g).const_mul _

theorem roof_major (d : 0 ≤ θ) (s : 0 < ρ) (e : t ∈ Set.Ioo (0:ℝ) 1)
    {x y : ℂ} (p : ‖x‖ ≤ envelope θ t + 1) (q : ‖y‖ ≤ envelope θ t + 1) :
    ‖x-y‖ ^ ρ ≤ roof θ ρ t := by
  have a := e.1
  have b := sub_pos.mpr e.2
  let F := max (t ^ (-θ)) ((1-t) ^ (-θ))
  have i : 1 ≤ F := (Real.one_le_rpow_of_pos_of_le_one_of_nonpos a e.2.le
    (neg_nonpos.mpr d)).trans (le_max_left _ _)
  have j : 0 ≤ t ^ (-θ) := by positivity
  have l : 0 ≤ (1-t) ^ (-θ) := by positivity
  have h : ‖x-y‖ ≤ (80 * Real.exp θ + 2)*F := by
    have m : t ^ (-θ) + (1-t) ^ (-θ) ≤ 2 * F := by
      dsimp [F]
      exact add_le_add (le_max_left _ _) (le_max_right _ _) |>.trans_eq (two_mul _).symm
    unfold envelope at p q
    linarith only [norm_sub_le x y,p,q,i,mul_le_mul_of_nonneg_left m (Real.exp_pos θ).le]
  refine (Real.rpow_le_rpow (norm_nonneg _) h s.le).trans ?_
  rw [roof,Real.mul_rpow (by positivity) (zero_le_one.trans i)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [← neg_mul,Real.rpow_mul a.le,Real.rpow_mul b.le]
  rcases le_total (t ^ (-θ)) ((1-t) ^ (-θ)) with w|w
  · unfold F;rw [max_eq_right w];exact le_add_of_nonneg_left (by positivity)
  unfold F;rw [max_eq_left w];exact le_add_of_nonneg_right (by positivity)

#print axioms roof_major
#print axioms roof_integrable

end YMCS.Torus.WilsonLoop.Time.Separation
