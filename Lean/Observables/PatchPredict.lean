import PatchBlend

/-!
# Compare the compact prediction with the straight path at all nearby links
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

variable {s t w : List Dir}

variable {ι : Type} [Fintype ι] {z₁ : ι → ℂ} {F₁ : ι → Spins R}


def nextGrid (l : ℕ+) (G : α → Shape) : α → Shape := fun a => Cells.fine l (G a)

variable {x₁ : Points (nextGrid l G)} {P₁ : Fields R (nextGrid l G)}

def cornerAt (l : ℕ+) (y : Points G) : Points (nextGrid l G) := fun a => Cells.start l (y a)

def parentAt (l : ℕ+) (x : Points (nextGrid l G)) : Points G := fun a => parent l _ (x a)

lemma Beside.corners (h : Beside x y) (l : ℕ+) : Beside (cornerAt l x) (cornerAt l y) := by
  obtain ⟨C,t⟩ := h
  refine ⟨C*l.val,fun a => scaled_restore l ?_⟩
  rw [cornerAt,cornerAt,corner_distance]
  exact t a

lemma to_corner (x : Points (nextGrid l G)) : Beside x (cornerAt l (parentAt l x)) :=
  ⟨3*l.val,fun a => scaled_restore l (home_price l (x a))⟩

lemma arrived (l : ℕ+) (y : Points G) (i : Axis) :
    arrive (cornerAt l y) (TreeQuotient.segment i l.val) = cornerAt l (hop y (i,false)) := by
  funext a
  rw [arrive,TreeQuotient.length]
  exact (Cells.aligned (l:=l) (y a) i).symm

def coarse (l : ℕ+) (G : α → Shape) (P : Fields R (nextGrid l G)) : Fields R G :=
  fun a U => Vacuum.predict l _ (P a U)

def line (P : Fields R (nextGrid l G)) (y : Points G) (i : Axis) :=
  route P (cornerAt l y) (TreeQuotient.segment i l.val)

def bent (P : Fields R (nextGrid l G)) (y : Points G) (i : Axis) (r : Seeds l) :=
  route P (cornerAt l y) (Schur.Estimate.staple l i r)

lemma predicted (P : Fields R (nextGrid l G)) (y : Points G) (i : Axis) :
    Chosen (Schur.Estimate.weight l) (bent P y i) (legAt (coarse l G P) y (i,false)) := by
  intro a U
  rw [mix_value]
  exact ⟨(line P y i a U).val,rfl⟩

def SmallCoarse (x : Points (nextGrid l G)) (P : Fields R (nextGrid l G)) :=
  ∀ y, Beside (parentAt l x) y → ∀ i, CloseToOne R 2 (legAt (coarse l G P) y (i,false))

theorem SmoothPatch.predict (u : SmoothPatch x₁ P₁) (v : SmallCoarse x₁ P₁) (i : Axis) :
    ∃ K : Spins R, ∀ y, Beside (parentAt l x₁) y →
      WithFlux R K (legAt (coarse l G P₁) y (i,false)) (line P₁ y i) := by
  choose W hw using fun r : Seeds l =>
    u.detour (walks l r) (TreeQuotient.segment i l.val)
  have b (y) (h : Beside (parentAt l x₁) y) := (to_corner x₁).trans (h.corners l)
  have z (y) (h : Beside (parentAt l x₁) y) (r : Seeds l) :
      WithFlux R (W r) (bent P₁ y i r) (line P₁ y i) :=
    hw r _ (b y h)
  have f (y) (h : Beside (parentAt l x₁) y) :
      CloseToOne R 2 (line P₁ y i) := u.word (b y h) _
  have e : ∑ r, Schur.Estimate.weight l r = 1 := (Cells.grid l (fun _ => 1)).sum
  have r := same_site (parentAt l x₁)
  exact ⟨_,fun y h => (predicted P₁ _ i).transport e (v _ r i) (f _ r) (z _ r)
    (predicted P₁ y i) (v y h i) (f y h) (z y h)⟩

#print axioms Beside.corners
#print axioms to_corner
#print axioms arrived
#print axioms predicted
#print axioms SmoothPatch.predict

end YMCS.Marked.XJ.Match.Compatible.LocalLift
