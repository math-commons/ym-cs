import PatchSite

/-!
# Reverse either direction of an elementary crossing
-/
set_option autoImplicit false
noncomputable section
open Filter Finset
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.XJ.Match.Compatible.LocalLift
open YMCS.Torus YMCS.Torus.Cells YMCS.Torus.Vacuum
open YMCS.Torus.Vacuum.Slice YMCS.Torus.Vacuum.Slice.Continuation
open YMCS.Torus.Vacuum.Slice.Continuation.Combined.Axial
open YMCS.AbsoluteComposition YMCS.SpatialCost YMCS.Evaluation
open YMCS.MeanSeries YMCS.Ward.Path
variable {k : ℤ} {l : ℕ+} {τ : ℝ} {p : Setup l τ k}
variable {α : Type} {m n q : ℕ} {i j : Color}

variable {R : Family p α} {f g : Scalars R} {A B C D : Blocks R} {U V W Z : Spins R}

variable {K L : Spins R}

variable {G : α → Shape}

variable {x y z : Points G} {P : Fields R G} {b c : Dir}


structure SmoothPatch (x : Points G) (P : Fields R G) : Prop where
  link : ∀ y, Beside x y → ∀ i, CloseToOne R 2 (legAt P y (i,false))
  size : ∀ i j, CloseToOne R 4 (oneLoop P x i j)
  change : ∀ y, Beside x y → ∀ i j, Agrees R 5 (oneLoop P y i j) (oneLoop P x i j)

def Crosses (P : Fields R G) (x : Points G) (b c : Dir) (K : Spins R) :=
  ∀ y, Beside x y → WithFlux R K
    (legAt P y b * legAt P (hop y b) c) (legAt P y c * legAt P (hop y c) b)

lemma SmoothPatch.any_leg (e : SmoothPatch x P) (h : Beside x y) (b : Dir) :
    CloseToOne R 2 (legAt P y b) := by
  rcases b with ⟨i,s⟩
  cases s
  · exact e.link _ h i
  have t := (e.link _ (h.hop (i,true)) i).inv
  change CloseToOne R 2 (legAt P _ (flipDir (i,true)))⁻¹ at t
  rwa [back_leg,inv_inv] at t

lemma SmoothPatch.forward (e : SmoothPatch x P) (i j : Axis) :
    Crosses P x (i,false) (j,false) (oneLoop P x i j) := by
  intro y h
  refine WithFlux.of_relative (e.size i j)
    ((e.link _ h _).mul (e.link _ (h.hop _) _))
    ((e.link _ h _).mul (e.link _ (h.hop _) _)) ?_
  rw [square_word]
  exact e.change y h i j

lemma Crosses.swap (e : Crosses P x b c K) : Crosses P x c b K⁻¹ :=
  fun y h => (e y h).other

lemma Crosses.turn (e : Crosses P x b c K) (t : SmoothPatch x P) :
    Crosses P x (flipDir b) c K⁻¹ := by
  intro y h
  have u := h.hop (flipDir b)
  have z := open_square (e _ u) (t.any_leg u b) (t.any_leg (u.hop _) b)
  have w (v : Points G) : hop (hop v (flipDir b)) b = v := by
    have g := return_hop v (flipDir b)
    simpa only [flipDir,Bool.not_not] using g
  rw [w,hop_comm y (flipDir b) c] at z
  have j (v : Points G) : (legAt P (hop v (flipDir b)) b)⁻¹ = legAt P v (flipDir b) := by
    have g := back_leg P v (flipDir b)
    rw [show flipDir (flipDir b) = b by simp [flipDir]] at g
    rw [g,inv_inv]
  rwa [j,j] at z

lemma SmoothPatch.crossing (e : SmoothPatch x P) (b c : Dir) :
    ∃ K : Spins R, Crosses P x b c K := by
  rcases b with ⟨i,z⟩
  rcases c with ⟨j,w⟩
  cases z <;> cases w
  · exact ⟨_,e.forward i j⟩
  · exact ⟨_,((e.forward j i).turn e).swap⟩
  · exact ⟨_,(e.forward i j).turn e⟩
  exact ⟨_,(((e.forward j i).turn e).swap).turn e⟩

#print axioms SmoothPatch.any_leg
#print axioms SmoothPatch.forward
#print axioms Crosses.swap
#print axioms Crosses.turn
#print axioms SmoothPatch.crossing

end YMCS.Marked.XJ.Match.Compatible.LocalLift
