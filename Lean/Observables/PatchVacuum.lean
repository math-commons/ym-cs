import PatchExpansion

/-!
# Actual stationary branches preserve the pure gauge orbit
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


lemma unit_patch (p : Setup l τ k) (N : Shape) : InPatch p (1 : Field N) :=
  ⟨0,by rw [norm_zero];exact p.room.live.le,Continuation.exp_zero _⟩

lemma edge_unit {A P : Field (Cells.fine l M) → ℝ}
    {B : Branch l M β₀ τ A} {E : Branch l M β₀ τ P}
    {S : Field M → Field (Cells.fine l M)} (v : ClassicalEdge p B E S) :
    Equivalent 1 (S 1) := by
  have w := v.center 0 (by rw [norm_zero];exact p.room.live.le)
  rw [Continuation.exp_zero,Slice.center_one] at w
  exact w

theorem preserves_vacuum (v : Arc p Y₀ β₀ T d₁) {U : Field N}
    (h : InPatch p U) (e : Equivalent 1 U) : Equivalent 1 (T U) := by
  induction v with
  | stop => exact e
  | cons edge tail ih =>
    exact frame_join (edge_unit edge)
      (edge.respects (unit_patch _ _) (tail.small U h) (ih h e))

def IsFlat (U : Field M) := ∀ x i j, Torus.face U x i j = 1

lemma flat {Y : Field M} (e : Equivalent (1 : Field M) Y) : IsFlat Y := by
  obtain ⟨g,rfl⟩ := e
  intro x i j
  rw [face_rotated]
  simp [Torus.face]

def ZeroIfFlat (f : Field M → ℂ) := ∀ U, IsFlat U → f U = 0

lemma vacuum_test {g : Field N → ℂ} {F : Series (AngleSlot N)}
    (h : Continuation.Gate p.t) (r : FieldSeries p.t p.c g F)
    (v : ∀ U, InPatch p U → Equivalent 1 U → g U = 0) :
    Ward.Link.OnVacuum F (p.t/2) := by
  have y : Continuous (fun V : Frames N => Torus.rotate V 1) := by
    apply continuous_pi
    intro i
    unfold Torus.rotate
    fun_prop
  have a := y.tendsto 1
  rw [show Torus.rotate (1 : Frames N) 1 = 1 from by funext i;simp [Torus.rotate]] at a
  filter_upwards [a.eventually (read_close h r)] with V w
  exact w.2.trans (v _ w.1 ⟨V,rfl⟩)

theorem vacuum_difference {g : Field N → ℂ} {f : Field M → ℂ} {F : Series (AngleSlot N)}
    (v : Arc p Y₀ β₀ T d₁) (d : 0 < d₁) (a : ZeroIfFlat f) (b : ZeroIfFlat g)
    (r : FieldSeries p.t p.c (fun U => f (T U) - g U) F) :
    Ward.Link.OnVacuum F (p.t/2) := by
  apply vacuum_test (v.gate d) r
  intro U h e
  rw [a _ (flat (preserves_vacuum v h e)),b _ (flat e),sub_self]

#print axioms unit_patch
#print axioms edge_unit
#print axioms preserves_vacuum
#print axioms flat
#print axioms vacuum_test
#print axioms vacuum_difference

end YMCS.Marked.XJ.Match.Compatible.LocalLift
