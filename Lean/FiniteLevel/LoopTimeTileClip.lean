import LoopTimeTileResize
/-!
# Spatial edits and simultaneous same-date factors survive clipping the time period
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

open YMCS.Marked.FiniteLevel.Flow
open LengthChange (Port)
variable {a b r : ℕ}
variable {F : Plane.Links (LengthChange.rect a b r r) → ℂ}

open scoped Matrix.Norms.L2Operator

lemma slice_fill (X : Plane.Links N) : slice 0 (Spatial.fill X) = X := by
  funext a
  rw [slice,Spatial.fill,dif_pos (show a.2.castSucc.val < 2 from a.2.isLt)]
  rfl

lemma Covered.clipped {H : Plane.Links (LengthChange.rect a b r s) → ℂ}
    (p : Covered H n m) : Covered (N:=LengthChange.rect a b r r) H n m := by
  obtain ⟨b₀,b₁,c,z,v⟩ := p
  refine ⟨b₀,b₁,c,z,fun U => ?_⟩
  let X := slice 0 U
  have h := v (Spatial.fill (N:=LengthChange.rect a b r s) X)
  rw [slice_fill] at h
  have j := rect_same (a:=a) (b:=b) (r:=r) (s:=s)
    (x:=Plane.join z 0) (y:=Plane.join z 0) X rfl rfl n m
  refine h.trans_eq ?_
  have w := insertion_zero (Spatial.box (N:=LengthChange.rect a b r r) z n m) U
  exact congrArg (fun u : ℂ => 2 * (1-u.re)) (j.trans w)

variable {H : Plane.Links N → ℂ}

lemma Covered.box (x : Plane.Base N) (p : n ≤ (N 0).val) (q : m ≤ (N 1).val) :
    Covered (fun X => (Spatial.box x n m).eval X - 1) n m := by
  let R := Spatial.box x n m
  refine ⟨p,q,R.cont.sub continuous_const,x,fun U => ?_⟩
  change ‖(insertion R 0).fn U - 1‖^2 ≤ 2 * (1 - (R.value U).re)
  rw [insertion_zero]
  have a := half_trace_diff (R.hol U) 1
  have u : (1:SU).val.trace / 2 = 1 := by
    change (1:Block).trace / 2 = 1
    simp
  rw [u] at a
  rw [Contour.half,← wilson_norm]
  exact pow_le_pow_left₀ (norm_nonneg _) a 2

lemma Covered.mul {F : Plane.Links N → ℂ} (p : Covered F n m) (c : Continuous H)
    (h : ∀ X, ‖H X‖ ≤ 1) : Covered (fun X => F X * H X) n m := by
  obtain ⟨j,k,t,x,y⟩ := p
  refine ⟨j,k,t.mul c,x,fun U => le_trans ?_ (y U)⟩
  rw [norm_mul]
  exact pow_le_pow_left₀ (by positivity)
    (mul_le_of_le_one_right (norm_nonneg _) (h _)) 2


lemma Covered.change (A B : Spatial N) (x : Plane.Base N)
    (p : n ≤ (N 0).val) (q : m ≤ (N 1).val)
    (z : ∀ U, ‖A.value U - B.value U‖^2 ≤ 2 * (1 - ((Spatial.box x n m).value U).re)) :
    Covered (fun X => A.eval X - B.eval X) n m := by
  refine ⟨p,q,A.cont.sub B.cont,x,fun U => ?_⟩
  change ‖(insertion A 0).fn U - (insertion B 0).fn U‖^2 ≤ _
  rw [insertion_zero,insertion_zero]
  exact z U

end Tile

#print axioms Tile.slice_fill
#print axioms Tile.Covered.clipped
#print axioms Tile.Covered.box
#print axioms Tile.Covered.mul
#print axioms Tile.Covered.change

end YMCS.Torus.WilsonLoop.Time
