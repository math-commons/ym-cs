import StepMatrices

/-!
# Splitting an actual stationary arc into consecutive single steps
-/
set_option autoImplicit false
noncomputable section
open Filter Finset
open scoped Topology ComplexConjugate Classical NNReal YMCS.AbsoluteSeries
namespace YMCS.Marked.XJ.Match.Compatible.LocalLift
open YMCS.Torus YMCS.Torus.Cells YMCS.Torus.Vacuum
open YMCS.Torus.Vacuum.Slice YMCS.Torus.Vacuum.Slice.Continuation
open YMCS.Torus.Vacuum.Slice.Continuation.Combined.Axial
open YMCS.AbsoluteComposition YMCS.SpatialCost YMCS.Evaluation
open YMCS.MeanSeries YMCS.Ward.Path YMCS.Ward.Curvature
open YMCS.AbsoluteSeries YMCS.RowSubstitution
variable {k : ℤ} {l : ℕ+} {τ : ℝ} {p : Setup l τ k}
variable {M N P : Shape} {i j d n : ℕ} {C D K q : ℝ}
variable {X : Atlas l N} {V : Views l N}
variable {x : Site M} {y : Site N} {f g : Field M → ℂ} {S : Field M → Field N}

variable {B : Moves l N} {G : Field N → ℂ} {m : ℕ} {vac : Prop}
variable {u : Site (subGrid l N n)} {z : RootsAt l N} {R : Reports l N}

open YMCS.Torus.Prediction
open YMCS.Torus.Vacuum.Slice.ScoreRows.Propagation
variable {v : AngleSlot M → ℝ} {A : ℝ → AngleSlot M → ℝ}

variable {Y : Field M → ℝ} {β : ℝ} {T : Field N → Field M}


abbrev Visits (l : ℕ+) (N : Shape) := ∀ i, Field N → Field (subGrid l N i)
abbrev Actions (l : ℕ+) (N : Shape) :=
  ∀ i, Field (subGrid l N i) → Field (subGrid l N (i+1))

def OneStage (p : Setup l τ k) (A : Field M → Field N) :=
  ∃ (Y : Field N → ℝ) (β : ℝ), Arc p Y β A 1

structure ScheduleAt (p : Setup l τ k) (Y : Field M → ℝ) (β : ℝ)
    (T : Field N → Field M) (d : ℕ) (S : Visits l N) (A : Actions l N) : Prop where
  visits : ∀ i ≤ d, Suffix p Y β T d i (S i)
  step : ∀ i < d, OneStage p (A i)
  join : ∀ i < d, S (i+1) = A i ∘ S i

lemma shift_suffix {A : Field M → Field P} {Q : Field M → ℝ}
    {F : Field N → Field (subGrid l N i)} {Y' : Field P → ℝ}
    (h : Suffix p Q (β/l.val) T d i F) (v : i ≤ d)
    (r : ∀ {m : ℕ} {U : Field (subGrid l N i) → Field M}, Arc p Q (β/l.val) U m →
      Arc p Y' β (A ∘ U) (m+1)) :
    Suffix p Y' β (A ∘ T) (d+1) i F := by
  obtain ⟨Z,D,b,u,e⟩ := h
  refine ⟨Z,A ∘ D,?_,?_,?_⟩
  · rw [show d+1-i = d-i+1 by omega,pow_succ',← div_div]
    exact b
  · rw [show d+1-i = d-i+1 by omega]
    exact r u
  rw [e];rfl

lemma next_schedule {A : Field (subGrid l N d) → Field M} {R : Field N → Field (subGrid l N d)}
    {Q : Field (subGrid l N d) → ℝ}
    {S : Visits l N} {Z : Actions l N}
    (h : ScheduleAt p Q (β/l.val) R d S Z)
    (e : OneStage p A) (u : Arc p Y β (A ∘ R) (d+1))
    (v : ∀ i ≤ d, Suffix p Y β (A ∘ R) (d+1) i (S i)) :
    ∃ S Z, ScheduleAt p Y β (A ∘ R) (d+1) S Z := by
  have g := u.shape
  subst M
  refine ⟨Function.update S (d+1) (A ∘ R),Function.update Z d A,?_,?_,?_⟩
  · intro i a
    rcases eq_or_lt_of_le a with rfl|b
    · rw [Function.update_self]
      obtain ⟨_,q⟩ := entire u
      exact (suffix_end q).symm ▸ q
    rw [Function.update_of_ne b.ne]
    exact v _ (by omega)
  · intro i a
    by_cases b : i = d
    · subst i;rw [Function.update_self];exact e
    rw [Function.update_of_ne b]
    exact h.step _ (by omega)
  intro i a
  rw [Function.update_of_ne a.ne]
  by_cases b : i = d
  · subst i
    rw [Function.update_self,Function.update_self,← suffix_end (h.visits _ le_rfl)]
  rw [Function.update_of_ne (show i+1 ≠ d+1 by omega),Function.update_of_ne b]
  exact h.join _ (by omega)

theorem split_steps (v : Arc p Y β T d) :
    ∃ S A, ScheduleAt p Y β T d S A := by
  induction v with
  | stop Y β =>
    obtain ⟨F,v⟩ := entire (Arc.stop (p:=p) Y β)
    refine ⟨Function.update (fun _ _ => 1) 0 F,fun _ _ => 1,?_,?_,?_⟩
    · intro i h
      rw [Nat.eq_zero_of_le_zero h,Function.update_self]
      exact v
    · intro i h;omega
    intro i h;omega
  | @cons M N β A P B E C T d edge path ih =>
    have z := path.shape
    subst M
    obtain ⟨S,Z,h⟩ := ih
    refine next_schedule h ⟨A,β,Arc.cons edge (.stop _ _)⟩ (Arc.cons edge path) ?_
    intro i u
    exact shift_suffix (h.visits i u) u (fun w => Arc.cons edge w)

lemma OneStage.respects {A : Field M → Field N} (h : OneStage p A)
    {U W : Field M} (e : InPatch p U) (v : InPatch p W) (w : Equivalent U W) :
    Equivalent (A U) (A W) := by
  obtain ⟨_,_,u⟩ := h
  cases u with
  | cons a b =>
    cases b
    exact a.respects e v w

lemma OneStage.pure {A : Field M → Field N} (h : OneStage p A)
    {U : Field M} (e : InPatch p U) (w : Equivalent 1 U) :
    Equivalent 1 (A U) := by
  obtain ⟨_,_,u⟩ := h
  exact preserves_vacuum u e w

#print axioms shift_suffix
#print axioms next_schedule
#print axioms split_steps
#print axioms OneStage.respects
#print axioms OneStage.pure

end YMCS.Marked.XJ.Match.Compatible.LocalLift
