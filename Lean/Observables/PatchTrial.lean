import PatchGrid

/-!
# Comparing gauge-equivalent lifts at arbitrary fractional marks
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
abbrev SamplesAt (p : Setup l τ k) (a : ℝ) (h : 4 ≤ l.val) :=
  Fields (trials p a h) (nextGrid l Window.M)


def Window.delta (z : Window p a₀) (i : Torus.Label) (U : Field z.N) : ℂ :=
  (l.val:ℂ)^4*Torus.Y 1 (z.T U) (fineMark p a₀ z) i -
    Torus.Y 1 (Vacuum.predict l z.M (z.T U)) (z.site z.M) i

def MatchAt (V : SamplesAt p a₀ h) :=
  ∀ᶠ z in (trials p a₀ h).along, ∀ U, InPatch p U → Equivalent (z.T U) (V z U)

def CloverSmooth (p : Setup l τ k) (a : ℝ) (h : 4 ≤ l.val) :=
  ∃ V : SamplesAt p a h, MatchAt V ∧ SmoothPatch (fineMark p a) V ∧ SmallCoarse (fineMark p a) V

lemma prediction_invariant (l : ℕ+) (M : Shape) (g : Frames (Cells.fine l M))
    (U : Field (Cells.fine l M)) (x : Site M) (i : Torus.Label) :
    Torus.Y 1 (Vacuum.predict l M (Torus.rotate g U)) x i =
      Torus.Y 1 (Vacuum.predict l M U) x i := by
  rw [Slice.covariance,Y_rotated]

set_option maxHeartbeats 800000 in
theorem CloverSmooth.delta (v : CloverSmooth p a₀ h) (i : Torus.Label) :
    Holds (trials p a₀ h) 9 (fun z => z.delta i) := by
  obtain ⟨V,e,u,w⟩ := v
  apply (u.compare w i).congr
  filter_upwards [e] with z t U m
  obtain ⟨g,d⟩ := t U m
  unfold pairAt coarse Window.delta
  rw [d,Y_rotated,mark_parent]
  exact congrArg (fun v : ℂ => (l.val:ℂ)^4*Torus.Y 1 (z.T U) (fineMark p a₀ z) i - v) (prediction_invariant l z.M g (z.T U) (z.site z.M) i)

lemma Holds.rated (x : Holds R n f) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ a in R.along,
      Rated p (R.base a) (f a) (C * R.t a ^ n) := by
  obtain ⟨C,c,e⟩ := x
  refine ⟨C,c,?_⟩
  filter_upwards [e] with a v
  obtain ⟨X,b,s⟩ := v
  refine ⟨0,X,b,?_⟩
  simpa using s

theorem CloverSmooth.rated (v : CloverSmooth p a₀ h) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ z in (trials p a₀ h).along, ∀ i : Torus.Label,
      Rated p (z.site z.N) (z.delta i) (C * stepSize l z.d ^ 9) := by
  choose C c t using fun i => (v.delta i).rated
  have a := Finset.sum_nonneg (s:=(univ : Finset Torus.Label)) (f:=C) (fun i _ => (c i).le)
  refine ⟨(∑ i, C i)+1,by positivity,?_⟩
  filter_upwards [eventually_all.mpr t] with z u i
  exact (u i).relax (mul_le_mul_of_nonneg_right
    ((single_le_sum (f:=C) (fun j _ => (c j).le) (mem_univ i)).trans (le_add_of_nonneg_right one_pos.le)) (pow_nonneg (step_pos l z.d).le _))

#print axioms prediction_invariant
#print axioms CloverSmooth.delta
#print axioms Holds.rated
#print axioms CloverSmooth.rated

end YMCS.Marked.XJ.Match.Compatible.LocalLift
