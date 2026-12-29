import PatchVacuum

/-!
# First coefficients from ordinary derivatives of real link tests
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


open YMCS.Ward YMCS.AbsoluteSeries
variable {g₀ : Field N → ℂ} {F₀ : Series (AngleSlot N)}

lemma scalar_read (s : FieldSeries p.t p.c g₀ F₀) (u : AngleSlot N → ℝ) (h : ‖u‖ ≤ p.c) :
    Ward.Scalar.value F₀ u = g₀ (expPoint p.t u) := by
  have b := unit_box (h.trans (chart_small p).le)
  exact (Ward.Scalar.read _ F₀ b).symm.trans (s _ h b)

lemma raw_zero (s : FieldSeries p.t p.c g₀ F₀) (e : g₀ 1 = 0) :
    Ward.Scalar.value F₀ 0 = 0 := by
  have w : ‖(0:AngleSlot N → ℝ)‖ ≤ p.c := by rw [norm_zero];exact p.room.live.le
  rw [scalar_read s _ w,Continuation.exp_zero,e]

def TestSlope (p : Setup l τ k) (g : Field N → ℂ) :=
  ∀ i, HasDerivAt (fun t : ℝ => g (expPoint p.t (t • Ward.Scalar.basis i))) 0 0

lemma initial_zero (s : FieldSeries p.t p.c g₀ F₀) (e : g₀ 1 = 0)
    (h : TestSlope p g₀) (i : AngleSlot N) :
    Ward.Scalar.jetC F₀ 1 (Ward.Scalar.basis i) = 0 := by
  let v := Ward.Scalar.basis i
  have t : Tendsto (fun x : ℝ => x • v) Ward.line (𝓝 0) := by
    simpa using Ward.approach.smul (tendsto_const_nhds (x:=v))
  have d := h i
  rw [hasDerivAt_iff_tendsto_slope_zero] at d
  have w := Ward.Scalar.first F₀ (raw_zero s e) (tendsto_const_nhds (x:=v))
  have z : Tendsto (fun x : ℝ => x⁻¹ • Ward.Scalar.const Empty
      (Ward.Scalar.value F₀ (x • v))) Ward.line (𝓝 0) := by
    have m := d.norm
    rw [norm_zero] at m
    refine squeeze_zero_norm' ?_ m
    filter_upwards [t.norm.eventually (ge_mem_nhds (by simpa using p.room.live))] with x a
    rw [scalar_read s _ a,zero_add,zero_smul,Continuation.exp_zero,e,sub_zero,
      norm_smul,norm_smul]
    exact le_of_eq (congrArg (‖x⁻¹‖ * ·) (norm_atom _ _))
  apply Ward.Scalar.faithful
  rw [map_zero]
  exact tendsto_nhds_unique w z

theorem no_low (s : FieldSeries p.t p.c g₀ F₀) (e : g₀ 1 = 0)
    (h : TestSlope p g₀) (m : AngleSlot N →₀ ℕ) (b : (AbsoluteComposition.slots m).card < 2) :
    entry m F₀ = 0 := by
  have a := Ward.Scalar.slots_sum m
  rcases show (AbsoluteComposition.slots m).card = 0 ∨ (AbsoluteComposition.slots m).card = 1 by omega with q|q
  · rw [card_eq_zero.mp q,sum_empty] at a
    rw [← a,← Ward.Scalar.origin]
    exact raw_zero s e
  obtain ⟨z,k⟩ := card_eq_one.mp q
  rw [k,sum_singleton] at a
  rw [← a,← Ward.Scalar.linear]
  exact initial_zero s e h z.1

#print axioms scalar_read
#print axioms raw_zero
#print axioms initial_zero
#print axioms no_low

end YMCS.Marked.XJ.Match.Compatible.LocalLift
