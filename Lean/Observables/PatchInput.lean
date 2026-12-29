import PatchGerm

/-!
# A real derivative test for the one-step errors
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


def NoVacuum (p : Setup l τ k) (f : Field M → ℂ) :=
  ∀ U, InPatch p U → Equivalent 1 U → f U = 0

lemma pure_change {g : Field N → ℂ} {f : Field M → ℂ}
    (v : Arc p Y₀ β₀ T d₁) (a : ZeroIfFlat f) (b : ZeroIfFlat g)
    (V : Field N → Field M) (e : ∀ U, InPatch p U → Equivalent (T U) (V U)) :
    NoVacuum p (fun U => f (V U) - g U) := by
  intro U h q
  change f (V U) - g U = 0
  rw [a _ (flat (frame_join (preserves_vacuum v h q) (e _ h))),b _ (flat q),sub_self]

def inputFee (p : Setup l τ k) (R : ClassicalLift.Stage (AngleSlot N))
    (W : Weight (AngleSlot N →₀ ℕ)) (D : ℝ) (f : Field R.M → ℂ) :=
  ∃ (x : Site R.M) (F : Series (AngleSlot R.M)) (s : ℝ),
    0 ≤ s ∧ (∀ G, cost W G ≤ s * cost (ClassicalLift.localWeight R p.s₂.disk.data.pos x) G) ∧
    s * cost (siteCost p.s₂.r p.s₂.disk.data.pos.le x) F ≤ D ∧
    FieldSeries p.t p.c f F

def Piece (p : Setup l τ k) (R : ClassicalLift.Stage (AngleSlot N))
    (V : Field N → AngleSlot R.M → ℝ) (W : Weight (AngleSlot N →₀ ℕ)) (D : ℝ)
    (vac : Prop) (g : Field N → ℂ) :=
  ∃ f : Field R.M → ℂ, inputFee p R W D f ∧ f 1 = 0 ∧ TestSlope p f ∧
    (vac → NoVacuum p f) ∧ ∀ U, InPatch p U → g U = f (view p V U)

lemma Piece.link (u : StageRead p R₀ V₀) (v : Piece p R₀ V₀ W₀ D₀ False g₀) :
    ∃ Z, Gain R₀ p.s₂.disk.data.pos 2 D₀ W₀ Z ∧ FieldSeries p.t p.c g₀ Z := by
  obtain ⟨f,⟨x,F,s,h,b,c,r⟩,e,t,_,q⟩ := v
  exact ⟨_,⟨x,F,s,h,b,c,no_low r e t,rfl⟩,
    chart_equal (u.pull r) (fun U a => (q U a).symm)⟩

lemma Piece.plaquette (h : Continuation.Gate p.t)
    (u : StageRead p R₀ V₀) (v : Piece p R₀ V₀ W₀ (D₀*R₀.b^2) True g₀) :
    ∃ Z, ClassicalLift.Defect R₀ p.s₂.disk.data.pos (p.t/2) D₀ 1 W₀ Z ∧
      FieldSeries p.t p.c g₀ Z := by
  obtain ⟨f,⟨x,F,s,a,b,c,r⟩,e,t,j,q⟩ := v
  exact ⟨_,⟨x,F,s,a,b,by rw [one_pow,one_mul];exact c,
    no_low r e t,vacuum_test h r (j trivial),rfl⟩,
    chart_equal (u.pull r) (fun U a => (q U a).symm)⟩

lemma first_link (u : StageRead p R₀ V₀)
    {f : Field R₀.M → ℂ} (c : inputFee p R₀ W₀ D₀ f) (e : f 1 = 0)
    (b : ∀ U, InPatch p U → g₀ U = f (view p V₀ U)) (r : FieldSeries p.t p.c g₀ F₀) :
    Gain R₀ p.s₂.disk.data.pos 1 D₀ W₀ F₀ := by
  obtain ⟨x,F,s,h,t,q,y⟩ := c
  refine ⟨x,F,s,h,t,q,?_,chart_unique r (chart_equal (u.pull y) (fun U a => (b U a).symm))⟩
  intro m w
  have a := Ward.Scalar.slots_sum m
  rw [card_eq_zero.mp (by omega : (AbsoluteComposition.slots m).card = 0),sum_empty] at a
  rw [← a,← Ward.Scalar.origin]
  exact raw_zero y e

#print axioms pure_change
#print axioms Piece.link
#print axioms Piece.plaquette
#print axioms first_link

end YMCS.Marked.XJ.Match.Compatible.LocalLift
