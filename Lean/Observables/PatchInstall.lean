import PatchMove

/-!
# A moving patch at any observation point and depth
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


structure Installed (p : Setup l τ k) (C : ℝ) (d : ℕ) (z : Axis → ℝ)
    (J : Field N → AngleSlot M → ℝ) : Prop where
  angle : ∀ {D : ℝ} {y : Site M}, dist (locate (pinned M z)) (locate y) ≤ D → ∀ a i,
    Charged p z (angleEntry J a y i) (reach p D * C * stepSize l d^2)
  curl : ∀ a i j, Charged p z (turnEntry J a (pinned M z) i j)
    (reach p 0 * C * stepSize l d^4)
  diff : ∀ {D : ℝ} {y : Site M}, dist (locate (pinned M z)) (locate y) ≤ D →
    ∀ i j a b, Charged p z (fun U => loopEntry p J i j a b y U -
      loopEntry p J i j a b (pinned M z) U) (changeFee p D*C*stepSize l d^5)

theorem LateRows.install (v : LateRows p C₀ a₁) (c : 0 < C₀) :
    ∀ᶠ d : ℕ in atTop, ∀ {M N : Shape} {Y : Field M → ℝ}
      {β : ℝ} {T : Field N → Field M}, Arc p Y β T d → a₁*l.val^d ≤ β →
      ∀ z : Axis → ℝ, ∃ J, InFrame p T J ∧ Installed p C₀ d z J := by
  filter_upwards [v] with d g M N Y β T path e z
  have u := path.shape
  subst M
  obtain ⟨J,X,b,s⟩ := g path e
  exact ⟨J,b,fun h => s.link_at h,s.curl_at z,fun h => s.loop_at c h⟩

lemma LateRows.pick (v : LateRows p C₀ a₁) (c : 0 < C₀) (h : 4 ≤ l.val) :
    ∃ E : Angles (trials p a₁ h) (nextGrid l Window.M),
    MatchAt (physical E) ∧ ∀ᶠ z in (trials p a₁ h).along,
      Installed p C₀ z.d z.location (E z) := by
  have t : ∀ᶠ z in (trials p a₁ h).along, ∃ J, InFrame p z.T J ∧
      Installed p C₀ z.d z.location J := by
    apply eventually_comap.mpr
    filter_upwards [v.install c] with d u z e
    subst d
    exact u z.lift z.stop z.location
  let E : Angles (trials p a₁ h) (nextGrid l Window.M) :=
    fun z => if h : ∃ J, InFrame p z.T J ∧ Installed p C₀ z.d z.location J
      then h.choose else 0
  have q : ∀ᶠ z in (trials p a₁ h).along, InFrame p z.T (E z) ∧
      Installed p C₀ z.d z.location (E z) := by
    filter_upwards [t] with z b
    simp only [E,dif_pos b]
    exact b.choose_spec
  exact ⟨E,q.mono (fun _ b => b.1.matchAt),q.mono (fun _ b => b.2)⟩

#print axioms LateRows.install
#print axioms LateRows.pick

end YMCS.Marked.XJ.Match.Compatible.LocalLift
