import PeakLocalSelect
/-!
# A single negative sine test at every sufficiently small fixed smoothing width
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

def Negative (U : Field M) (h t m : ℝ) (V : Axis → Sections M) :=
  h^3 * (m * exterior h (transport U) V + sineTerm U h V) < -t

theorem Cap.negative (u : Cap U h) (a : Scales h t s R c N)
    (small : t ≤ 1) (low : h ≤ t^3) (wide : Wide M h R)
    (hm : 0 ≤ m) (hq : 0 ≤ q) (hl : 0 ≤ l)
    (g : Quad (radius h o) h R (4*geo R N) c (dual U h))
    (e : ceilingCost m q l R c N t < (s/6)^3) :
    ∃ n, Width U h t n ∧ ∀ W : Axis → Uniform M,
      Spread (direct U) (dual U h) W q → (∀ i, ‖W i‖ ≤ l) →
      Force U h W (radius h o) (2*geo R N+16*t) t →
      (∃ i, PeakOn (zone (radius h o) s) (trial U h n i)) →
      Negative U h t m (probe o h R N (trial U h n)) := by
  obtain ⟨n,w,f⟩ := u.obstruction a small low wide hm hq hl g
  refine ⟨n,w,?_⟩
  intro W row size force keep
  obtain ⟨i,peak⟩ := keep
  unfold Negative
  by_contra! b
  have hp : 0 < h^3 := pow_pos a.mesh _
  have z : Stable U h m (t/h^3) (probe o h R N (trial U h n)) := by
    unfold Stable
    rw [← neg_div,div_le_iff₀ hp,mul_comm]
    exact b
  have hr : 0 < R := by linarith only [a.mesh,a.low,a.high]
  have h₀ := low.trans (pow_le_of_le_one a.width.le small (by norm_num : (3:ℕ) ≠ 0))
  have y := cost_mono hm hq hl hr a.mesh h₀ a.width.le le_rfl
    (δ:=t/h^3) (by rw [mul_div_cancel₀ _ hp.ne']) N c
  exact e.not_ge ((f W row size t _ i a.width.le force peak z).trans y)

#print axioms Cap.negative

end YMCS.Peak.Lattice
