import PeakWorkEven
/-!
# Amplitude before mesh for a two-sided local change
-/
set_option autoImplicit false
noncomputable section
open Finset Matrix
open scoped Classical RealInnerProductSpace Matrix.Norms.L2Operator
namespace YMCS.Peak.Lattice
open YMCS.Torus YMCS.Torus.Vacuum YMCS.Torus.Vacuum.Colour YMCS.Peak.Shift
open YMCS.Torus.Prediction
variable {M : Shape} {U : Field M} {o x y : Site M} {i j : Axis} {g f : SU}
variable {h t s r a b c l K G L R m q : ℝ} {n N : ℕ}
variable {u v w z : Colour.Triple} {X Y A B : Block}
variable {F : Axis → Uniform M} {V : Axis → Sections M}
variable {P : (Axis → Uniform M) →ₗ[ℝ] (Axis → Uniform M)} {paths : Axis → List (Tap Axis)}
variable {D E H B₀ : Axis → Uniform M} {δ : ℝ}

def smallRatio (t K : ℝ) := min 1 (t/(4*(|K|+1)))

lemma smallRatio_pos (ht : 0 < t) (K : ℝ) : 0 < smallRatio t K := by
  unfold smallRatio
  positivity

lemma smallRatio_le (t K : ℝ) : smallRatio t K ≤ 1 := min_le_left _ _

lemma smallRatio_pay (hp : 0 < a) (ha : a ≤ smallRatio t K) : K*a ≤ t/4 := by
  have u := (le_div_iff₀ (by positivity : 0 < 4*(|K|+1))).mp
    (ha.trans (min_le_right _ _))
  linarith only [u,hp,mul_le_mul_of_nonneg_right (le_abs_self K) hp.le]

theorem choose_change (ht : 0 < t) (b c : ℝ) :
    ∃ a h₀ : ℝ, 0 < a ∧ a ≤ 1 ∧ 0 < h₀ ∧ h₀ ≤ 1 ∧
      ∀ h, 0 < h → h ≤ h₀ → -t*a^2 + b*a^4 + c*h ≤ -(t*a^2/2) := by
  let a := smallRatio t b
  have p : 0 < a := smallRatio_pos ht _
  have e : a ≤ 1 := smallRatio_le _ _
  have q₀ : b*a^2 ≤ t/4 := smallRatio_pay (by positivity)
    (show a^2 ≤ a by nlinarith)
  refine ⟨a,smallRatio (t*a^2) c,p,e,smallRatio_pos (by positivity) _,smallRatio_le _ _,?_⟩
  intro h hh d
  linarith only [smallRatio_pay hh d,mul_le_mul_of_nonneg_right q₀ (sq_nonneg a)]

theorem one_sign {B : Field M → ℝ} (U : Field M) (V : Axis → Sections M)
    (z : B (twist U (a*h) V) + B (twist U (-a*h) V) - 2*B U ≤ h*(-(t*a^2/2))) :
    ∃ r : ℝ, |r| = |a| ∧ B (twist U (r*h) V) + (t*a^2/4)*h ≤ B U := by
  by_cases e : B (twist U (a*h) V) + (t*a^2/4)*h ≤ B U
  · exact ⟨a,rfl,e⟩
  exact ⟨-a,abs_neg a,by linarith only [z,e]⟩

#print axioms choose_change
#print axioms one_sign

end YMCS.Peak.Lattice
