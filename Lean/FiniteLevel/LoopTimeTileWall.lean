import LoopTimeTileArea
/-!
# Positive signed expectation on one site plane
-/
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Filter Finset
open scoped Classical Topology ComplexConjugate
namespace YMCS.Torus.WilsonLoop.Time
open LatticePaths Vacuum
variable {N : Shape}
open Bridge YMCS.Marked.FiniteLevel.FiveBox SiteCut
open scoped ComplexOrder
open YMCS.Marked

open scoped NNReal InnerProductSpace
open Grid (Data)
open History
variable {S : Data}
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable {φ : History → E}

namespace Tile
open Bar (trace bound cycle peel)
variable {i j k : Axis} {c : Cut N} {m n l s : ℕ} {β : ℝ}

variable (c : Cut N)

lemma fixed_on {f : Field N → ℂ}
    (p : ∀ U V : Field N, (∀ (x : Site N) (i : Axis), x c.axis = c.base → i ≠ c.axis → U (x,i) = V (x,i)) →
      f U = f V) (B U V : Field N) :
    f (c.paste B U V) = f B := by
  apply p
  intro x i h g
  refine c.paste_wall B U V (x,i) ?_
  simp [Cut.long,Cut.wall,g,Cut.height,Cut.coord,h]

def On (k : Axis) (x : Site N) (f : Field N → ℂ) : Prop :=
  ∀ U V : Field N, (∀ (y : Site N) (i : Axis), y k = x k → i ≠ k → U (y,i) = V (y,i)) →
    f U = f V

lemma rectangle_on (a : i ≠ k) (b : j ≠ k) (x : Site N) (n s : ℕ) :
    On k x (rectangle x i j n s).value := by
  intro U V h
  rw [Contour.value,Contour.value,rect,rect,run_trans a U V _ h,run_trans b U V _ h,
    run_trans b U V (reach i x n) (fun y r z => h y r (z.trans (other a x n))),
    run_trans a U V (reach j x s) (fun y r z => h y r (z.trans (other b x s)))]

lemma positive (d : EvenBox N) (b : 1 ≤ β) (l : ℕ) {x : Site N} {k : Axis}
    {f : Field N → ℂ} (p : On k x f) (h : Continuous f) (u : ∀ U, 0 ≤ f U) :
    0 ≤ expectation β l f := by
  obtain ⟨m,e⟩ := d k
  let c : Cut N := ⟨k,x k,m,e⟩
  have g : Boundary c (fun U => (f U).re) :=
    fun B U V => congrArg Complex.re (fixed_on c p B U V)
  have a := reflection c d b l (f:=fun _ => 1) continuous_const
    (fun _ _ _ => rfl) (Complex.continuous_re.comp h) g
    (fun U => (Complex.nonneg_iff.mp (u U)).1)
  have z (U : Field N) : ((f U).re:ℂ) = f U :=
    Complex.ext rfl (Complex.nonneg_iff.mp (u U)).2
  simpa only [Function.comp_apply,z,map_one,mul_one] using a

end Tile

#print axioms Tile.fixed_on
#print axioms Tile.rectangle_on
#print axioms Tile.positive

end YMCS.Torus.WilsonLoop.Time
