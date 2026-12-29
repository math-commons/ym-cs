import PatchWalk

/-!
# A common chart with link, ordinary curl and adjacent plaquette tests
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

variable {N : Shape} {d₁ : ℕ} {C₀ a₁ : ℝ}
variable {T : Field N → Field M} {J : Field N → AngleSlot M → ℝ}
variable {v₀ : Axis → ℝ}

open YMCS.Torus.Prediction


def loopEntry (p : Setup l τ k) (J : Field N → AngleSlot M → ℝ)
    (i j : Axis) (a b : Color) (x : Site M) (U : Field N) : ℂ :=
  (Torus.face (expPoint p.t (J U)) x i j).val a b

def angleEntry (J : Field N → AngleSlot M → ℝ) (a : Axis) (x : Site M) (i : Axis)
    (U : Field N) : ℂ := J U ((x,i),a)

def rowCost (p : Setup l τ k) (d : ℕ) (N : Shape) (x : Site (Cells.fine (dilation l d) N)) :=
  RowSubstitution.w (markCorner (dilation l d) N) p.s₂.disk.data.pos.le {inUnits l d x}

structure InFrame (p : Setup l τ k) (T : Field N → Field M)
    (J : Field N → AngleSlot M → ℝ) : Prop where
  stays : ∀ U, InPatch p U → ‖J U‖ ≤ p.c
  matchAt : ∀ U, InPatch p U → Equivalent (T U) (expPoint p.t (J U))

structure SmoothRows (p : Setup l τ k) (C : ℝ) (d : ℕ)
    (J : Field N → AngleSlot (Cells.fine (dilation l d) N) → ℝ)
    (X : Axis → Links (Cells.fine (dilation l d) N) (Series (AngleSlot N))) : Prop where
  reads : ∀ a x i, FieldSeries p.t p.c (angleEntry J a x i) (X a x i)
  link : ∀ a x i, cost (rowCost p d N x) (X a x i) ≤ C*unitScale l d
  curl : ∀ a x i j, cost (rowCost p d N x) (Ward.Path.curl (X a) x i j) ≤
    C*unitScale l d*unitScale l d
  adjacent : ∀ i j a b x u, ∃ Z,
    cost (rowCost p d N x) Z ≤ C*stepSize l d^5 ∧
    FieldSeries p.t p.c (fun U => loopEntry p J i j a b (x + Prediction.d _ u) U -
      loopEntry p J i j a b x U) Z

def LateRows (p : Setup l τ k) (C a : ℝ) :=
  ∀ᶠ d : ℕ in atTop, ∀ {N : Shape} {Y : Field (Cells.fine (dilation l d) N) → ℝ}
    {β : ℝ} {T : Field N → Field (Cells.fine (dilation l d) N)},
    Arc p Y β T d → a*l.val^d ≤ β → ∃ J X, InFrame p T J ∧ SmoothRows p C d J X

theorem LateRows.links (v : LateRows p C₀ a₁) : LateLinks p C₀ a₁ := by
  filter_upwards [v] with d h N Y β T path e
  obtain ⟨J,X,b,q⟩ := h path e
  refine ⟨X,?_,q.link,q.curl⟩
  intro u c
  have s : InPatch p (expPoint p.t u) := ⟨u,c,rfl⟩
  exact ⟨_,b.stays _ s,b.matchAt _ s,fun m i => q.reads i.2 i.1.1 i.1.2 u c m⟩

#print axioms LateRows.links

end YMCS.Marked.XJ.Match.Compatible.LocalLift
