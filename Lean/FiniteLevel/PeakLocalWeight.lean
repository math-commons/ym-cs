import PeakLocalCount
/-!
# Mesh-independent volume cost of the logarithmic cutoff
-/
set_option autoImplicit false
noncomputable section
open Finset Matrix
open scoped Classical RealInnerProductSpace Matrix.Norms.L2Operator
namespace YMCS.Peak.Lattice
open YMCS.Torus YMCS.Torus.Vacuum
open YMCS.Torus.Vacuum.Colour YMCS.Peak.Shift
variable {M : Shape} {h c b r : ℝ} {U : Field M} {x y : Site M} {i j : Axis} {g : SU}
variable {v : Sections M}
variable {V : Axis → Sections M} {δ m : ℝ}
variable {n : ℕ} {t q l : ℝ} {J : Uniform M →ₗ[ℝ] Uniform M} {W : Axis → Uniform M}
open YMCS.Torus.Prediction
variable {F : Axis → Uniform M} {χ ζ : Site M → ℝ} {p : ℝ} {v₀ : Uniform M}
variable {R L s a : ℝ} {ρ : Site M → ℝ} {C : ℝ → Uniform M → ℝ}
variable {A T : Finset (Site M)} {ω : List Axis}
variable {N k u : ℕ}

lemma InBall.weight_le (f : InBall χ ρ R) (a : ∀ x, |χ x| ≤ 1) :
    weight χ ≤ (zone ρ R).card := by
  have e (x : Site M) : (χ x)^2 ≤ if ρ x ≤ R then (1:ℝ) else 0 := by
    split
    · simpa using pow_le_pow_left₀ (abs_nonneg _) (a x) 2
    rename_i h₀
    have z : χ x = 0 := Classical.byContradiction fun b => h₀ (f x b)
    simp [z]
  refine (sum_le_sum (s:=univ) (fun x _ => e x)).trans_eq ?_
  rw [← sum_filter]
  simp [zone]

theorem shade_weight (o : Site M) (hh : 0 < h) (hr : h ≤ R) (hn : 0 < N) :
    h^3*weight (shade (radius h o) R N) ≤ (6*geo R N)^3 := by
  have a := hh.trans_le hr
  have w := (shade_in (radius h o) a N).weight_le (shade_small _ _ hn)
  have b := zone_card o hh (show h ≤ 2*geo R N by linarith only [hr,geo_le a N,a])
  exact (mul_le_mul_of_nonneg_left w (by positivity : 0 ≤ h^3)).trans
    (b.trans_eq (by ring))

#print axioms InBall.weight_le
#print axioms shade_weight

end YMCS.Peak.Lattice
