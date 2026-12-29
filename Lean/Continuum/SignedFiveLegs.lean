import SignedFiveNearby
/-! The normalized predictor uses only links in a bounded fine patch, even at its fallback. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.Shell.LocalPhase
open Torus Torus.Rigid Cyclic Stencil Replicas
open Torus.Bridge.Chart Torus.Vacuum Torus.Vacuum.Comparison
open Unpaired LinkRP
variable {N : Shape} {β : ℝ} {k : ℤ} {L : Period}
variable {r m : ℕ} {F G : Field N → ℂ}

open Torus.Cells Torus.Vacuum.Forest Torus.Vacuum.Slice
open Torus.Vacuum.Colour YMCS.LatticePaths Torus.Schur.Estimate
open YMCS.TreeQuotient (segment rev)
open scoped Matrix.Norms.L2Operator
variable {M : Shape} {l : ℕ+} {v ρ : ℝ} {R : ℕ}

variable {z x : Site N} {U V : Field N}

def Agree (r : ℕ) (U V : Field N) :=
  ∀ x : Site N, ∀ i : Axis, (∀ d : Axis, (x d).val < r) → U (x,i) = V (x,i)

lemma RoomAt.link (h : RoomAt z R (m+1) x) (e : Agree (2*R+1) U V) (d : Dir) :
    (links (slide z U)).U x d = (links (slide z V)).U x d := by
  rcases d with ⟨i,b⟩
  cases b
  · exact e _ i h.inside
  have t : RoomAt z R m (x-Pi.single i 1) := by
    simpa [links,sub_eq_add_neg] using h.move U (i,true)
  exact congrArg Inv.inv (e _ i t.inside)

lemma RoomAt.along (h : RoomAt z R r x) (e : Agree (2*R+1) U V) (p : List Dir)
    (b : p.length ≤ r) :
    (links (slide z U)).along x p = (links (slide z V)).along x p := by
  induction p generalizing x r with
  | nil => rfl
  | cons a p ih =>
    have t := h.weaken (show p.length+1 ≤ r from b)
    rw [Links.along,Links.along,t.link e]
    exact congrArg (_ * ·) (ih (t.move U a) le_rfl)

lemma RoomAt.predict {z : Site (Cells.fine l M)} {x : Site M}
    (h : RoomAt z R (reach l) (Cells.start l x)) {U V : Field (Cells.fine l M)}
    (e : Agree (2*R+1) U V) (i : Axis) :
    Vacuum.predict l M (slide z U) (x,i) = Vacuum.predict l M (slide z V) (x,i) := by
  have y (a : Seeds l) : (staple l i a).length ≤ reach l := by
    have := YMCS.MeanSeries.walk_length l a
    simp [staple,YMCS.TreeQuotient.segment,rev,reach]
    omega
  have f (a : Seeds l) := h.along e _ (y a)
  have g := h.along e (segment i l.val) (by simp [YMCS.TreeQuotient.segment,reach]; omega)
  apply Subtype.ext
  change Cells.predict l M (slide z U) x i = Cells.predict l M (slide z V) x i
  unfold staple at f
  simp only [Cells.predict,Prediction.prediction,f,g]

end YMCS.Marked.Shell.LocalPhase
end
