import JetStationaryMeas
/-!
# A real stationary reference for each of the two marks
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.XJ.Match.Compatible
open Torus Torus.Vacuum Torus.Cells Torus.Vacuum.Slice
open Torus.Vacuum.Slice.Continuation Torus.Vacuum.Comparison
open YMCS.Torus.Vacuum.Slice.Continuation.Combined.Axial
open YMCS.Torus.Vacuum.Slice.Continuation.Combined.Axial.RegularCover
open YMCS.MarkedIntegral (Bounded)
open YMCS.Ward.Path YMCS.AbsoluteSeries YMCS.AbsoluteComposition YMCS.Evaluation
open YMCS.HighForm.Series Real
open YMCS.SignedCover.TiltDisk

namespace Carry
variable {l : ℕ+} {τ : ℝ} {k : ℤ} {p : Setup l τ k}
    {M N : Shape} {β F a b c B : ℝ} {Y : Field M → ℝ} {A : Locations 2}
    {i : Fin 2} {f g : Field M → ℂ}
variable {r : Rule p} {X : Locations 2} {z ρ : ℝ} {f g : Frame r X z}

lemma Runs.even {f₀ : Field M → ℂ} (m : Runs p a Y β A i f₀ b) :
    Runs p a Y β A i (evenPart f₀) b := by
  constructor
  intro N T d path floor
  exact even_price (m.read path floor)

/-- The error relative to the transported real bare mark has the
same size as the small imaginary part. This estimate is in the
spatial chart norm modulo constants on every stationary interval. -/
structure Reference (f : Frame r X z) where
  φ : Fin 2 → Field f.grid → ℂ
  regular : regularMarks φ
  re : ∀ i U, (φ i U).im = 0
  size : ∀ i, Runs p r.a f.action f.scale X i (φ i) (r.leaf z f.scale)
  error : ∀ i, Runs p r.a f.action f.scale X i (fun U => f.state.φ i U - φ i U)
    (r.oddLeaf z f.scale)

namespace Reference

def start (f : Frame r X z) (v : OddState f.state) : Reference f where
  φ i := evenPart (f.state.φ i)
  regular i := (valid_parts (f.state.regular i)).1
  re _ _ := rfl
  size i := (f.state.marks i).even
  error i := by
    refine (v.one i).agree 0 ?_
    intro U _
    rw [sub_zero]
    exact sub_eq_of_eq_add' (split_parts _ _).symm

def move (q : f = g) (x : Reference f) : Reference g := q ▸ x

def value (x : Reference f) (u : f.Point) (i : Fin 2) := x.φ i (f.atPoint u)

lemma move_value (q : f = g) (x : Reference f) (u : g.Point) (i : Fin 2) :
    (move q x).value u i = x.value (Frame.move q.symm u) i := by
  subst g
  rfl

lemma move_both (q : f = g) (x : Reference f) (u : f.Point) (i : Fin 2) :
    (move q x).value (Frame.move q u) i = x.value u i := by
  subst g
  rfl

lemma oscillation (x : Reference f) (q : r.a ≤ f.scale) (u v : f.Point) (i : Fin 2) :
    ‖(f.mark u i - x.value u i) - (f.mark v i - x.value v i)‖ ≤ 2*r.oddLeaf z f.scale := by
  obtain ⟨c,e⟩ := ((x.error i).here q).point
  rw [two_mul]
  exact (norm_sub_le_norm_sub_add_norm_sub _ c _).trans (add_le_add (e u.val u.property)
    ((norm_sub_rev _ _).trans_le (e v.val v.property)))

#print axioms start
#print axioms oscillation
end Reference
end Carry
end YMCS.Marked.XJ.Match.Compatible
end
