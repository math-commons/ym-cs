import LoopTimeSlice
/-!
# Closed half support and reflection of Wilson traces in the time-zero plane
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

variable {n : ℕ} (e : (N 2).val = endIndex n + 1)

def origin : Cut N := ⟨2,0,n,e⟩

lemma short_height (x : Plane.Base N) (t : Stamp N) :
    (origin e).height (Plane.join x t) = t.val := by
  change (t - 0).val = t.val
  rw [sub_zero]

lemma short_edge (j : Fin 2) : (origin e).long j.castSucc = false := by
  change decide (j.castSucc = (2:Axis)) = false
  fin_cases j <;> decide

lemma slice_zero (B U V : Field N) : slice 0 ((origin e).paste B U V) = slice 0 B := by
  funext a
  apply Cut.paste_wall
  rw [short_edge]
  exact ⟨rfl,Or.inl ((short_height e a.1 0).trans ZMod.val_zero)⟩

def Early (t : Stamp N) := t.val + t.val ≤ (N 2).val

lemma slice_near (t : Stamp N) (h : Early (N:=N) t) (B U V : Field N) :
    slice t ((origin e).paste B U V) = slice t ((origin e).paste B U U) := by
  have d : (N 2).val = (origin e).width + (origin e).width := (origin e).period_width
  unfold Early at h
  funext a
  apply Cut.paste_near
  rw [short_edge,Cut.inside,short_height]
  simp
  omega

lemma slice_mirror (t : Stamp N) (U : Field N) :
    slice t ((origin e).mirror U) = slice (-t) U := by
  funext a
  have z : (origin e).image (Plane.join a.1 t) = Plane.join a.1 (-t) := by
    funext i
    fin_cases i
    · exact Cut.image_ne _ _ (by change (0:Axis) ≠ 2; decide)
    · exact Cut.image_ne _ _ (by change (1:Axis) ≠ 2; decide)
    · change (origin e).image (Plane.join a.1 t) (origin e).axis = -t
      rw [Cut.image_same]
      change (0:Stamp N) + 0 - t = -t
      simp
  simp only [slice,Cut.mirror,Cut.edge,short_edge,Cut.foot,z,Bool.false_eq_true,↓reduceIte]

lemma insertion_near (C : Spatial N) (t : Stamp N) (h : Early (N:=N) t) :
    NearSide (origin e) (insertion C t).fn :=
  fun B U V => congrArg C.eval (slice_near e t h B U V)

lemma mirrored_value (C : Spatial N) (t : Stamp N) (U : Field N) :
    (insertion C t).fn ((origin e).mirror U) = (insertion C (-t)).fn U :=
  congrArg C.eval (slice_mirror e t U)

def defect (C : Spatial N) (U : Field N) := 1 - ‖(insertion C 0).fn U‖^2

lemma defect_cont (C : Spatial N) : Continuous (defect C) :=
  continuous_const.sub ((insertion C 0).cont.norm.pow 2)

lemma defect_nonnegative (C : Spatial N) (U : Field N) : 0 ≤ defect C U :=
  sub_nonneg.mpr (pow_le_one₀ (norm_nonneg _) ((insertion C 0).bound U))

lemma defect_boundary (C : Spatial N) : Boundary (origin e) (defect C) := by
  intro B U V
  simp only [defect,insertion,slice_zero]

#print axioms short_height
#print axioms short_edge
#print axioms slice_zero
#print axioms slice_near
#print axioms slice_mirror
#print axioms insertion_near
#print axioms mirrored_value
#print axioms defect_cont
#print axioms defect_nonnegative
#print axioms defect_boundary

end YMCS.Torus.WilsonLoop.Time
