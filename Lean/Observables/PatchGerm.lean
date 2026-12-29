import PatchDerivative

/-!
# Passing from real chart identities to equalities of analytic rows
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

variable {J₁ : Field N → AngleSlot (Cells.fine (dilation l d₁) N) → ℝ}
variable {X₁ : Axis → Links (Cells.fine (dilation l d₁) N) (Series (AngleSlot N))}

open YMCS.Ward.Curvature
variable {K₀ : ℝ}

variable {L₀ : Atlas l N}

variable {D₀ q₀ : ℝ}

variable {Y₀ : Field M → ℝ} {β₀ : ℝ}

open YMCS.AbsoluteSeries YMCS.RowSubstitution
variable {R₀ : ClassicalLift.Stage (AngleSlot N)} {W₀ : Weight (AngleSlot N →₀ ℕ)}
variable {V₀ : Field N → AngleSlot R₀.M → ℝ}
variable {g₀ : Field N → ℂ} {F₀ G₀ : Series (AngleSlot N)}


lemma chart_unique (a : FieldSeries p.t p.c g₀ F₀) (b : FieldSeries p.t p.c g₀ G₀) :
    F₀ = G₀ := by
  apply Degrees.germ_ext
  have u : ∀ᶠ x : AngleSlot N → ℝ in 𝓝 0, ‖x‖ ≤ p.c :=
    (tendsto_id.norm.eventually (ge_mem_nhds (by simpa using p.room.live)))
  filter_upwards [u] with v q w
  exact (a v q w).trans (b v q w).symm

structure StageRead (p : Setup l τ k) (R : ClassicalLift.Stage (AngleSlot N))
    (V : Field N → AngleSlot R.M → ℝ) : Prop where
  unit : Ceiling R p.s₂.disk.data.pos 1
  box : ∀ U, InPatch p U → ‖V U‖ ≤ p.c
  entries : ∀ a x i, FieldSeries p.t p.c (angleEntry V a x i) (R.A a x i)

def view (p : Setup l τ k) (V : Field N → AngleSlot M → ℝ) := fun U => expPoint p.t (V U)

lemma StageRead.pull (u : StageRead p R₀ V₀) {g : Field R₀.M → ℂ}
    {F : Series (AngleSlot R₀.M)} (v : FieldSeries p.t p.c g F) :
    FieldSeries p.t p.c (g ∘ view p V₀)
      (subst F (atSlot AnalyticHistory.tail AnalyticHistory.axis AnalyticHistory.color R₀.A)) := by
  intro x a h
  have t := u.box (expPoint p.t x) ⟨x,a,rfl⟩
  have b := unit_box (t.trans (chart_small p).le)
  rw [Function.comp_apply,view,← v _ t b]
  let q : AngleSlot R₀.M → _ := fun i => resize R₀.b⁻¹ (locate i.1.1)
  apply AbsoluteComposition.eval R₀.p p.s₂.disk.data.pos.le Set.univ q F _
    (fun _ => Set.mem_univ _) (fun i => u.unit i.2 i.1.1 i.1.2)
  intro i
  refine (u.entries i.2 i.1.1 i.1.2 x a h).trans ?_
  rw [unitPoint,Occurrence.point]
  rfl

lemma chart_scale (a : FieldSeries p.t p.c g₀ F₀) (b : ℝ) :
    FieldSeries p.t p.c (fun U => b • g₀ U) (b • F₀) := by
  intro x h e
  rw [map_smul,a x h e]

lemma chart_equal (a : FieldSeries p.t p.c g₀ F₀) {g : Field N → ℂ}
    (b : ∀ U, InPatch p U → g₀ U = g U) : FieldSeries p.t p.c g F₀ :=
  fun x h e => (a x h e).trans (b _ ⟨x,h,rfl⟩)

#print axioms chart_unique
#print axioms StageRead.pull
#print axioms chart_scale
#print axioms chart_equal

end YMCS.Marked.XJ.Match.Compatible.LocalLift
