import PatchChart

/-!
# A common injectivity radius for every lattice and real angle chart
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


def SingleChart (t : ℝ) :=
  ∀ a : Angular.R, ‖a‖ ≤ t/2 → Angular.angle (Angular.put a) = a

lemma chart_choice : NearZero (fun _ t => SingleChart t) := by
  obtain ⟨r,h,g⟩ := Metric.eventually_nhds_iff_ball.mp undo_entry
  refine ⟨1,one_pos,fun _ _ _ => ⟨r,h,?_⟩⟩
  intro t _ b a c
  apply g
  rw [Metric.mem_ball,dist_zero_right]
  linarith

lemma recover_link (z : SingleChart p.t) {u : AngleSlot N → ℝ} (h : ‖u‖ ≤ p.c)
    (i : Site N × Axis) : Angular.angle (expPoint p.t u i) = ScoreRows.Propagation.atField (p.t/2) u i := by
  apply z
  have t := half_pos p.pos
  apply (pi_norm_le_iff_of_nonneg t.le).mpr
  intro j
  change ‖p.t/2 * u (i,j)‖ ≤ _
  rw [norm_mul,Real.norm_of_nonneg t.le]
  exact mul_le_of_le_one_right t.le ((norm_le_pi_norm u _).trans (h.trans (chart_small p).le))

theorem chart_injective (z : SingleChart p.t) {u v : AngleSlot N → ℝ}
    (h : ‖u‖ ≤ p.c) (g : ‖v‖ ≤ p.c) (e : expPoint p.t u = expPoint p.t v) : u = v := by
  funext i
  have m := recover_link z h i.1
  rw [e,recover_link z g] at m
  exact mul_left_cancel₀ (half_pos p.pos).ne' (congrFun m.symm i.2)

def selectAngles (p : Setup l τ k) (U : Field N) : AngleSlot N → ℝ :=
  if a : InPatch p U then a.choose else 0

lemma select_on (z : SingleChart p.t) (u : AngleSlot N → ℝ) (h : ‖u‖ ≤ p.c) :
    selectAngles p (expPoint p.t u) = u := by
  have t : InPatch p (expPoint p.t u) := ⟨u,h,rfl⟩
  rw [selectAngles,dif_pos t]
  exact chart_injective z t.choose_spec.1 h t.choose_spec.2

theorem fields_from_rows {T : Field N → Field (Cells.fine (dilation l d₁) N)}
    (z : SingleChart p.t) (e : ReadsArc p T X₁) :
    ∃ V, InFrame p T V ∧
      ∀ a x j, FieldSeries p.t p.c (angleEntry V a x j) (X₁ a x j) := by
  unfold ReadsArc at e
  choose! V b v c using e
  refine ⟨fun U => V (selectAngles p U),⟨?_,?_⟩,?_⟩
  · rintro _ ⟨u,h,rfl⟩
    rw [select_on z u h]
    exact b u h
  · rintro _ ⟨u,h,rfl⟩
    rw [select_on z u h]
    exact v u h
  · intro a x j u h w
    rw [angleEntry,select_on z u h]
    exact c u h w ((x,j),a)

#print axioms chart_choice
#print axioms recover_link
#print axioms chart_injective
#print axioms select_on
#print axioms fields_from_rows

end YMCS.Marked.XJ.Match.Compatible.LocalLift
