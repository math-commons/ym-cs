import PatchInput

/-!
# Identifying telescopes by their values on the real output chart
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

variable {R₁ : ℕ → ClassicalLift.Stage (AngleSlot N)}
variable {V₁ : ∀ i, Field N → AngleSlot (R₁ i).M → ℝ}
variable {d₂ : ℕ}


def ChartSum (p : Setup l τ k) (W : Weight (AngleSlot N →₀ ℕ))
    (C : ℝ) (d : ℕ) (Z : ℕ → (Field N → ℂ) → Prop) (g : Field N → ℂ) :=
  ∃ (f : Field N → ℂ) (G : Series (AngleSlot N)) (e : ℕ → Field N → ℂ),
    cost W G ≤ C ∧ FieldSeries p.t p.c f G ∧
    (∀ i < d, Z i (e i)) ∧ ∀ U, InPatch p U → g U = f U + ∑ i ∈ range d, e i U

lemma ChartSum.assemble {Z : ℕ → (Field N → ℂ) → Prop}
    (r : ChartSum p W₀ C₀ d₁ Z g₀) (P : ℕ → Series (AngleSlot N) → Prop)
    (h : ∀ i < d₁, ∀ g, Z i g → ∃ X, P i X ∧ FieldSeries p.t p.c g X) :
    ∃ (G : Series (AngleSlot N)) (E : ℕ → Series (AngleSlot N)),
      cost W₀ G ≤ C₀ ∧ (∀ i < d₁, P i (E i)) ∧
      FieldSeries p.t p.c g₀ (G + ∑ i ∈ range d₁, E i) := by
  obtain ⟨f,G,e,c,a,v,w⟩ := r
  choose! E s y using fun i b => h i b _ (v i b)
  refine ⟨G,E,c,s,fun x b t => ?_⟩
  rw [map_add,a x b t,map_sum,w _ ⟨x,b,rfl⟩]
  exact congrArg (_ + ·) (sum_congr rfl (fun i hi => y i (mem_range.mp hi) x b t))

def LinkSum (p : Setup l τ k) (R : ℕ → ClassicalLift.Stage (AngleSlot N))
    (V : ∀ i, Field N → AngleSlot (R i).M → ℝ) (W : Weight (AngleSlot N →₀ ℕ))
    (C D : ℝ) (n : ℕ) :=
  ChartSum p W C n (fun i => Piece p (R i) (V i) W (D * (R i).b) False)

def FaceSum (p : Setup l τ k) (R : ℕ → ClassicalLift.Stage (AngleSlot N))
    (V : ∀ i, Field N → AngleSlot (R i).M → ℝ) (W : Weight (AngleSlot N →₀ ℕ))
    (C : ℝ) (K : ℕ → ℝ) (n : ℕ) :=
  ChartSum p W C n (fun i => Piece p (R i) (V i) W (K i * (R i).b^2) True)

lemma LinkSum.charge (z : LinkSum p R₁ V₁ W₀ C₀ D₀ d₁ g₀)
    (u : ∀ i < d₁, StageRead p (R₁ i) (V₁ i)) (b : FieldSeries p.t p.c g₀ F₀) :
    ∃ (G : Series (AngleSlot N)) (E : ℕ → Series (AngleSlot N)),
      F₀ = G + ∑ i ∈ range d₁, E i ∧ cost W₀ G ≤ C₀ ∧
      ∀ i < d₁, Gain (R₁ i) p.s₂.disk.data.pos 2 (D₀*(R₁ i).b) W₀ (E i) := by
  obtain ⟨G,E,c,q,w⟩ := ChartSum.assemble z
    (fun i => Gain (R₁ i) p.s₂.disk.data.pos 2 (D₀*(R₁ i).b) W₀)
    (fun i e _ f => Piece.link (u i e) f)
  exact ⟨G,E,chart_unique b w,c,q⟩

lemma FaceSum.charge {K : ℕ → ℝ} (z : FaceSum p R₁ V₁ W₀ C₀ K d₁ g₀)
    (h : Continuation.Gate p.t) (u : ∀ i < d₁, StageRead p (R₁ i) (V₁ i)) :
    ∃ (G : Series (AngleSlot N)) (E : ℕ → Series (AngleSlot N)),
      cost W₀ G ≤ C₀ ∧
      (∀ i < d₁, ClassicalLift.Defect (R₁ i) p.s₂.disk.data.pos (p.t/2) (K i) 1 W₀ (E i)) ∧
      FieldSeries p.t p.c g₀ (G + ∑ i ∈ range d₁, E i) :=
  ChartSum.assemble z _ (fun i e _ f => Piece.plaquette h (u i e) f)

#print axioms ChartSum.assemble
#print axioms LinkSum.charge
#print axioms FaceSum.charge

end YMCS.Marked.XJ.Match.Compatible.LocalLift
