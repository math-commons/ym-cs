import LevelBendBox
/-!
# Endpoints of a finite family of local complex translations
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
def point (p : ι → Shift E F) (s : Finset ι) (x : ι → E) (i : ι) :=
  if i ∈ s then (p i).motion 1 (x i) else (p i).embed (x i)

def jac (p : ι → Shift E F) (s : Finset ι) (x : ι → E) :=
  ∏ i ∈ s, (1+(p i).slope (x i))

def density (p : ι → Shift E F) (A : (ι → F) → ℂ) (s : Finset ι) (x : ι → E) :=
  A (point p s x) * jac p s x

def sweep (p : ι → Shift E F) (K : Set E) :=
  {z : ι → F | ∀ i, ∃ t ∈ Set.Icc (-1:ℝ) 2, ∃ w ∈ K, z i = (p i).motion t w}

lemma point_mem (p : ι → Shift E F) (s : Finset ι) (hx : x ∈ box ι K) :
    point p s x ∈ sweep p K := by
  intro i
  by_cases h : i ∈ s
  · exact ⟨1,by constructor <;> norm_num,x i,in_box.mp hx i,if_pos h⟩
  exact ⟨0,by constructor <;> norm_num,x i,in_box.mp hx i,by simp [point,h,Shift.motion]⟩

lemma continuous_density [Fintype ι] (s : Finset ι)
    (h : ∀ z ∈ sweep p K, AnalyticAt ℂ A z) :
    ContinuousOn (density p A s) (box ι K) := by
  have c : Continuous (point p s) := by
    refine continuous_pi fun i => ?_
    unfold point
    by_cases hi : i ∈ s
    · simp only [if_pos hi]
      exact (p i).contMotion.comp (continuous_const.prodMk (continuous_apply i))
    simp only [if_neg hi]
    exact (p i).embed.continuous.comp (continuous_apply i)
  have j : Continuous (jac p s) := by
    exact continuous_finsetProd s fun i _ =>
      continuous_const.add ((p i).contSlope.comp (continuous_apply i))
  exact (fun x hx => ((h _ (point_mem p s hx)).continuousAt.comp
    c.continuousAt).continuousWithinAt.mul j.continuousWithinAt)

#print axioms point_mem
#print axioms continuous_density

end Bend

end YMCS.Level.PureGuard
