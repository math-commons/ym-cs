import WOffsetAxis
/-! Reading canonical lower-corner fractions off a torus grid. -/
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Filter Finset
open scoped Classical Topology ComplexConjugate ComplexOrder
namespace YMCS.Torus.WilsonLoop.Time.Separation
open LatticePaths Vacuum Bridge YMCS.Marked.FiniteLevel.FiveBox SiteCut YMCS.Marked
open Marked.Ball.Selection Marked.Ball.Slot.PairSum
open Profile
variable {N : Shape} {β : ℝ} {k r n a b : ℕ}

open Profile.Quadrature.Reconstruction
open scoped InnerProductSpace
variable {M : ℕ → Shape} {b₀ : ℕ → ℝ} {θ α γ s t : ℝ}
    {X Y : ℕ → ℕ} {u d f : ℕ → ℤ} {v w : ∀ i, Plane.Base (M i)}

def fraction (v : UnitAddCircle) := (AddCircle.equivIco (1:ℝ) 0 v).val

def Gap (α γ : ℝ) (z : UnitAddCircle) := fraction z ∈ Set.Ioo γ (1-α)

def Separated (α γ : ℝ) (z : Area) := Gap α γ z.1 ∧ Gap α γ z.2

lemma fraction_cast {x : ℝ} (h : x ∈ Set.Ico (0:ℝ) 1) :
    fraction (x:UnitAddCircle) = x := by
  unfold fraction
  rw [AddCircle.equivIco_coe_eq (show x ∈ Set.Ico (0:ℝ) (0+1) by simpa using h)]

lemma fraction_at {z : UnitAddCircle} (l : 0 ≤ γ) (d : Gap α γ z) :
    ContinuousAt fraction z := by
  have p : z ≠ ((0:ℝ):UnitAddCircle) := by
    intro e
    have g := d.1
    rw [e,fraction_cast (by constructor <;> norm_num)] at g
    exact (not_lt_of_ge l) g
  exact continuous_subtype_val.continuousAt.comp (AddCircle.continuousAt_equivIco 1 0 p)

lemma from_chart (m : ∀ i, Cubic (M i)) (j : Axis)
    (v : ∀ i, ZMod (M i j).val) {z : UnitAddCircle} (l : 0 ≤ γ)
    (d : Gap α γ z) (e : Tendsto (fun i => ZMod.toAddCircle (v i)) atTop (𝓝 z)) :
    Near (span M) atTop (fun i => ((v i).val:ℤ)) (fraction z) := by
  refine ((fraction_at l d).tendsto.comp e).congr fun i => ?_
  have h : (0:ℝ) < (M i j).val := by exact_mod_cast (M i j).pos
  have q : ((v i).val:ℝ) / (M i j).val ∈ Set.Ico (0:ℝ) 1 :=
    ⟨by positivity,(div_lt_one h).mpr (by exact_mod_cast (v i).val_lt)⟩
  rw [Function.comp_apply,ZMod.toAddCircle_apply,fraction_cast q,Int.cast_natCast]
  exact congrArg (((v i).val:ℝ) / ·) (congrArg Nat.cast (m i j))

lemma first_slot (v : Plane.Base N) (q : ZMod (N 0).val) :
    StripFrame.first.offset v (q.val:ℤ) = (q,v.2) := by
  have z : StripFrame.first.axes 2 = 0 := rfl
  ext
  · change Function.update (Plane.join v 0 : Site N) (0:Axis) ((q.val:ℤ):ZMod (N 0).val) 0 = q
    rw [Function.update_self,Int.cast_natCast,ZMod.natCast_zmod_val]
  · simp [StripFrame.offset,base,StripFrame.setAt,z];rfl

lemma second_slot (v : Plane.Base N) (q : ZMod (N 1).val) :
    StripFrame.second.offset v (q.val:ℤ) = (v.1,q) := by
  have z : StripFrame.second.axes 2 = 1 := rfl
  ext
  · simp [StripFrame.offset,base,StripFrame.setAt,z];rfl
  · change Function.update (Plane.join v 0 : Site N) (1:Axis) ((q.val:ℤ):ZMod (N 1).val) 1 = q
    rw [Function.update_self,Int.cast_natCast,ZMod.natCast_zmod_val]

#print axioms from_chart
#print axioms first_slot
#print axioms second_slot

end YMCS.Torus.WilsonLoop.Time.Separation
