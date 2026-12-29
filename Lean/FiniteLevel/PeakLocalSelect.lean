import PeakLocalMonotone
/-!
# Choose the number of annuli before the width and the mesh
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
variable {o : Site M} {d₀ : ℝ}

lemma choose_count (hs : 0 < s) (m q l R c : ℝ) :
    ∃ N : ℕ, 0 < N ∧ ceilingCost m q l R c N 0 < (s/6)^3 := by
  let v := 16*R^2 * (108+72*m) * (648*c)
  have hp : 0 < (s/6)^3 := by positivity
  obtain ⟨N,a⟩ := exists_nat_gt (max 0 (v/(s/6)^3))
  have hn := (le_max_left _ _).trans_lt a
  have b := (div_lt_iff₀ hp).mp ((le_max_right _ _).trans_lt a)
  refine ⟨N,by exact_mod_cast hn,?_⟩
  have eq : ceilingCost m q l R c N 0 = v/N := by
    unfold ceilingCost budgetAt price v
    ring
  rw [eq,div_lt_iff₀ hn,mul_comm]
  exact b

theorem choose_geometry (hs : 0 < s) (m q l c : ℝ) :
    ∃ (R : ℝ) (N : ℕ) (t₀ : ℝ), s ≤ R ∧ 14 ≤ R ∧ 55296*c ≤ R ∧
      0 < N ∧ 0 < t₀ ∧ t₀ ≤ 1 ∧ ∀ t, 0 < t → t ≤ t₀ →
      ceilingCost m q l R c N t < (s/6)^3 := by
  let R := max s (max 14 (55296*c))
  obtain ⟨N,hn,e⟩ := choose_count hs m q l R c
  let z := ceilingCost m q l R c N
  obtain ⟨d,dp,v⟩ := Metric.continuousAt_iff.mp
    ((cost_cont m q l R c N).continuousAt (x:=0)) _ (sub_pos.mpr e)
  refine ⟨R,N,min 1 (d/2),le_max_left _ _,(le_max_left _ _).trans (le_max_right _ _),
    (le_max_right _ _).trans (le_max_right _ _),hn,by positivity,min_le_left _ _,?_⟩
  intro t ht ht₀
  have a : dist t 0 < d := by
    rw [Real.dist_eq,sub_zero,abs_of_pos ht]
    linarith only [ht₀.trans (min_le_right _ _),dp]
  have b := v a
  rw [Real.dist_eq] at b
  linarith only [(abs_lt.mp b).2]

#print axioms choose_count
#print axioms choose_geometry

end YMCS.Peak.Lattice
