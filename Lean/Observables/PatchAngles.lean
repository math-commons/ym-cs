import PatchGenerator

/-!
# A local test using only angle, curl and variation of plaquettes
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

variable {x₁ : Points (nextGrid l G)} {P₁ : Fields R (nextGrid l G)}

variable {a₀ : ℝ}

variable {h : 4 ≤ l.val}

open scoped NNReal YMCS.AbsoluteSeries
variable {M : Shape} {x₀ : Site M} {r : ℝ} {hr : 0 ≤ r}
variable {d₀ z₀ : Series (AngleSlot M)}

variable {E : Angles R G}


def physical (E : Angles R G) : Fields R G := fun a U => expPoint p.t (E a U)

def rowAt (E : Angles R G) (x : Points G) (j : Axis) : Triples R :=
  fun i a U => E a U ((x a,j),i)

def curlAt (E : Angles R G) (x : Points G) (i j : Axis) :=
  rowAt E x i + rowAt E (hop x (i,false)) j -
    rowAt E (hop x (j,false)) i - rowAt E x j

structure RegularPatch (x : Points G) (E : Angles R G) : Prop where
  angle : ∀ y, Beside x y → ∀ i, ReadsSmall R 2 (rowAt E y i)
  curl : ∀ i j, ReadsSmall R 4 (curlAt E x i j)
  change : ∀ y, Beside x y → ∀ i j, Agrees R 5
    (oneLoop (physical E) y i j) (oneLoop (physical E) x i j)

lemma RegularPatch.tangent (h : RegularPatch x E) (e : Beside x y) (i : Axis) :
    Tangent R (rowAt E y i) (legAt (physical E) y (i,false)) :=
  (h.angle y e i).tangent (fun _ _ => rfl)

theorem RegularPatch.smooth (h : RegularPatch x E) : SmoothPatch x (physical E) := by
  refine ⟨fun _ e i => (h.tangent e i).small,fun i j => ?_,h.change⟩
  rw [← square_word]
  exact (h.tangent (same_site x) i).square (h.tangent (one_forward x i) j)
    (h.tangent (same_site x) j) (h.tangent (one_forward x j) i)
    (by simpa only [curlAt,sub_right_comm] using h.curl i j)

theorem patch_late
    (E : Angles (trials p a₀ h) (nextGrid l Window.M))
    (e : MatchAt (physical E)) (v : RegularPatch (fineMark p a₀) E) :
    ∃ D, LateDifference p D a₀ :=
  CloverSmooth.late (h:=h) ⟨_,e,v.smooth,v.smooth.coarse_small⟩

#print axioms RegularPatch.tangent
#print axioms RegularPatch.smooth
#print axioms patch_late

end YMCS.Marked.XJ.Match.Compatible.LocalLift
