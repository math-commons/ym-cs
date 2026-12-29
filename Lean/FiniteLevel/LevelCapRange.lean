import LevelFaceBudget
/-!
# One bare cutoff for all depths on the fixed physical torus
-/
set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical ComplexConjugate
namespace YMCS.Level

open Filter Real YMCS.Marked.FiniteLevel YMCS.Marked.FiniteLevel.FiveBox
open scoped Topology
variable {k m j : ℕ} {A δ : ℝ}


open YMCS.Torus SiteCut SiteCut.Positive
variable {B : Schedule} {s : Shape3} {r : ℝ}


def Starting (B : Schedule) (k : ℕ) (δ r : ℝ) (s : Shape3) (j : ℕ) :=
  ∀ S : Set (Field (site B s j)), MeasurableSet S → small (site B s j) r ⊆ S →
    ∀ ρ : ℝ, 0 ≤ ρ → 16 * (π*δ) * ρ ≤ k*r →
      Captured (betaAt B j) k (4*((B.ell:ℝ)^j*ρ)) S

theorem initial_range (hr : 0 < r) (b : π*δ ≤ 1) (w : π*δ ≤ allowance r) :
    ∀ᶠ k : ℕ in atTop, Even k → ∀ g : Grid A δ k m, 4 ≤ g.scheme.H →
      ∀ s, faces s ≤ 648 → ∀ j, Starting g.scheme k δ r s j := by
  obtain ⟨t,h⟩ := eventually_atTop.1 (Positive.uniform (by norm_num : (0:ℝ)<648) hr)
  filter_upwards [((tendsto_natCast_atTop_atTop (R:=ℝ)).eventually
    (eventually_ge_atTop t))] with k tk
  intro e g hv s hs j S sme sub ρ hp hc
  obtain ⟨a,d,v⟩ := priced g b w j
  refine h _ (le_trans tk a) k e d _ (even_mesh g hv s j) ?_ S sme sub _ (by positivity) ?_
  · rw [face_count]
    exact mul_le_mul hs (pow_le_pow_left₀ (by positivity) v _) (by positivity) (by norm_num)
  have q := mul_le_mul_of_nonneg_right hc (show (0:ℝ) ≤ (m:ℝ)^j by positivity)
  have f := mul_le_mul_of_nonneg_right (fraction g j) hr.le
  change 4*((m:ℝ)^j*ρ) ≤ _
  apply le_of_mul_le_mul_left _ (mul_pos Real.pi_pos g.small)
  linarith only [q,f]

theorem face_boxes (h : Boxes s) : faces s ≤ 648 := by
  rcases h with rfl|rfl|rfl|rfl|rfl <;>
    norm_num [faces,little,big,triple,sheet,FiveBox.cube]

theorem face_cells (h : Targets s) : faces (s * big) ≤ 648 ∧ faces (big * s) ≤ 648 := by
  rcases h with rfl|rfl|rfl <;> norm_num [faces,big,triple,sheet,FiveBox.cube]

#print axioms initial_range
#print axioms face_boxes
#print axioms face_cells

end YMCS.Level
