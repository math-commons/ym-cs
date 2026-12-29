import PatchSwap

/-!
# Bounded displacements on varying periodic grids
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


abbrev Points (G : α → Shape) := ∀ a, Site (G a)
abbrev Fields (R : Family p α) (G : α → Shape) := ∀ a, Field (R.grid a) → Field (G a)

variable {x y z : Points G} {P : Fields R G}

def Beside (x y : Points G) :=
  ∃ C : ℝ, ∀ a, dist (locate (x a)) (locate (y a)) ≤ C

lemma same_site (x : Points G) : Beside x x := ⟨0,fun _ => (dist_self _).le⟩

lemma Beside.symm (h : Beside x y) : Beside y x := by
  obtain ⟨C,e⟩ := h
  exact ⟨C,fun a => (dist_comm ..).trans_le (e a)⟩

lemma Beside.trans (h : Beside x y) (k : Beside y z) : Beside x z := by
  obtain ⟨C,e⟩ := h
  obtain ⟨D,w⟩ := k
  exact ⟨C+D,fun a => (dist_triangle _ _ _).trans (add_le_add (e a) (w a))⟩

def hop (x : Points G) (r : Dir) : Points G :=
  fun a => x a + TreeQuotient.signed (Prediction.d (G a)) r

def flipDir (r : Dir) : Dir := (r.1,!r.2)

lemma return_hop (x : Points G) (b : Dir) : hop (hop x b) (flipDir b) = x := by
  funext a
  rcases b with ⟨i,w⟩
  cases w <;> simp [hop,flipDir,TreeQuotient.signed]

lemma hop_comm (x : Points G) (b c : Dir) : hop (hop x b) c = hop (hop x c) b := by
  funext a
  exact add_right_comm _ _ _

lemma one_forward (x : Points G) (i : Axis) : Beside x (hop x (i,false)) :=
  ⟨1,fun _ => WilsonFree.step_len _ _⟩

lemma Beside.hop (h : Beside x y) (b : Dir) : Beside x (LocalLift.hop y b) := by
  apply h.trans
  rcases b with ⟨i,w⟩
  cases w
  · exact one_forward _ _
  have v := one_forward (LocalLift.hop y (i,true)) i
  change Beside _ (LocalLift.hop _ (flipDir (i,true))) at v
  rw [return_hop] at v
  exact v.symm

def legAt (P : Fields R G) (x : Points G) (r : Dir) : Spins R :=
  fun a U => (links (P a U)).U (x a) r

lemma back_leg (P : Fields R G) (x : Points G) (r : Dir) :
    legAt P (hop x r) (flipDir r) = (legAt P x r)⁻¹ := by
  funext a U
  exact (links (P a U)).inverse _ _

def oneLoop (P : Fields R G) (x : Points G) (i j : Axis) : Spins R :=
  fun a U => face (P a U) (x a) i j

lemma square_word (P : Fields R G) (x : Points G) (i j : Axis) :
    (legAt P x (i,false) * legAt P (hop x (i,false)) (j,false)) *
      (legAt P x (j,false) * legAt P (hop x (j,false)) (i,false))⁻¹ = oneLoop P x i j := by
  rw [mul_inv_rev,← mul_assoc]
  rfl

lemma WithFlux.other (w : WithFlux R K U V) : WithFlux R K⁻¹ V U := by
  refine WithFlux.of_relative w.small.inv w.second w.first ?_
  simpa only [mul_inv_rev,inv_inv] using w.relative.inv

lemma open_square (w : WithFlux R K (U*V) (W*Z))
    (u : CloseToOne R 2 U)
    (b : CloseToOne R 2 Z) :
    WithFlux R K⁻¹ (U⁻¹*W) (V*Z⁻¹) := by
  have h := (w.left u.inv).right b.inv
  rw [inv_mul_cancel_left] at h
  have y : U⁻¹*(W*Z)*Z⁻¹ = U⁻¹*W := by group
  rw [y] at h
  exact h.other

#print axioms same_site
#print axioms Beside.symm
#print axioms Beside.trans
#print axioms return_hop
#print axioms hop_comm
#print axioms one_forward
#print axioms Beside.hop
#print axioms back_leg
#print axioms square_word
#print axioms WithFlux.other
#print axioms open_square

end YMCS.Marked.XJ.Match.Compatible.LocalLift
