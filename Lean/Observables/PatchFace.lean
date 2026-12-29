import PatchPredict

/-!
# Cancel the two detours and retain exactly the area of the block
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


lemma WithFlux.change (u : WithFlux R K U V) (e : Agrees R 5 K L) : WithFlux R L U V :=
  ⟨u.small.same e.symm (by decide),u.first,u.second,u.eq.trans (e.right u.second)⟩

lemma SmoothPatch.straight (u : SmoothPatch x₁ P₁)
    (h : Beside (parentAt l x₁) y) (i j : Axis) :
    WithFlux R (oneLoop P₁ x₁ i j ^ (l.val*l.val))
      (line P₁ y i * line P₁ (hop y (i,false)) j)
      (line P₁ y j * line P₁ (hop y (j,false)) i) := by
  have t := u.rectangle i j l.val l.val _ ((to_corner x₁).trans (h.corners l))
  rw [arrived,arrived] at t
  exact t

theorem SmoothPatch.block (u : SmoothPatch x₁ P₁) (v : SmallCoarse x₁ P₁)
    (h : Beside (parentAt l x₁) y) (i j : Axis) :
    Agrees R 5 (oneLoop (coarse l G P₁) y i j) (oneLoop P₁ x₁ i j ^ (l.val*l.val)) := by
  obtain ⟨K,a⟩ := u.predict v i
  obtain ⟨L,b⟩ := u.predict v j
  have first := (a _ h).mul (b _ (h.hop (i,false)))
  have last := (b _ h).mul (a _ (h.hop (j,false)))
  have comm : Agrees R 5 (L*K) (K*L) :=
    ((b _ h).small.flip (a _ h).small).weaken (by decide)
  have r := (first.cancel (last.change comm) (u.straight h i j)).relative
  rw [square_word] at r
  exact r

lemma SmoothPatch.parent_patch (u : SmoothPatch x₁ P₁) (v : SmallCoarse x₁ P₁) :
    SmoothPatch (parentAt l x₁) (coarse l G P₁) := by
  have h := same_site (parentAt l x₁)
  exact ⟨v,fun i j => ((u.size i j).pow _).same (u.block v h i j) (by decide),
    fun _ e i j => (u.block v e i j).trans (u.block v h i j).symm⟩

#print axioms WithFlux.change
#print axioms SmoothPatch.straight
#print axioms SmoothPatch.block
#print axioms SmoothPatch.parent_patch

end YMCS.Marked.XJ.Match.Compatible.LocalLift
