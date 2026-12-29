import LevelBendSlice
/-!
# Jacobian products for a single insertion
-/
set_option autoImplicit false
noncomputable section
open Finset Filter MeasureTheory
open scoped Classical Topology
namespace YMCS.Level.PureGuard
namespace Bend
open YMCS.Contour
variable {ι E F : Type} [DecidableEq ι] [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℂ F]
    {i : ι} {K : Set E} {p : ι → Shift E F} {A : (ι → F) → ℂ}
    {s : Finset ι} {x : ι → E}
lemma jac_fixed (p : ι → Shift E F) (x : ι → E) (w : E) (hi : i ∉ s) :
    jac p s (Function.update x i w) = jac p s x := by
  apply prod_congr rfl
  intro j hj
  rw [Function.update_of_ne (show j ≠ i by rintro rfl; contradiction)]

lemma initial (p : ι → Shift E F) (x : ι → E) (w : E) (hi : i ∉ s) :
    point p s (Function.update x i w) = Function.update (point p s x) i ((p i).embed w) := by
  funext j
  by_cases e : j = i
  · subst j; simp [point,hi]
  simp [point,e]

lemma final (p : ι → Shift E F) (x : ι → E) (w : E) (i : ι) (s : Finset ι) :
    point p (insert i s) (Function.update x i w) =
      Function.update (point p s x) i ((p i).motion 1 w) := by
  funext j
  by_cases e : j = i
  · subst j; simp [point]
  simp [point,e]

lemma density_before (p : ι → Shift E F) (A : (ι → F) → ℂ)
    (x : ι → E) (w : E) (hi : i ∉ s) :
    density p A s (Function.update x i w) =
      cut A (point p s x) i ((p i).embed w) * jac p s x := by
  rw [density,jac_fixed _ _ _ hi,initial _ _ _ hi,cut]

lemma density_after (p : ι → Shift E F) (A : (ι → F) → ℂ)
    (x : ι → E) (w : E) (hi : i ∉ s) :
    density p A (insert i s) (Function.update x i w) =
      (cut A (point p s x) i ((p i).motion 1 w) * (1+(p i).slope w)) * jac p s x := by
  have e : jac p (insert i s) (Function.update x i w) =
      (1+(p i).slope w) * jac p s x := by
    unfold jac
    rw [prod_insert hi,Function.update_self]
    exact congrArg (_ * ·) (jac_fixed _ _ _ hi)
  rw [density,e,final,cut,mul_assoc]

#print axioms density_before
#print axioms density_after

end Bend

end YMCS.Level.PureGuard
