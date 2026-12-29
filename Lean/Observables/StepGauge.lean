import StepResponse

/-!
# Recovering all intermediate readings in the same frames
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
variable {J : Visits l N} {U : Actions l N} {Y₁ : Field (subGrid l N d) → ℝ}
variable {T₁ : Field N → Field (subGrid l N d)}


def follow (p : Setup l τ k) (B : Moves l N) (v : Field N → AngleSlot (subGrid l N 0) → ℝ) :
    Views l N
  | 0 => v
  | n+1 => B n ∘ view p (follow p B v n)

variable {v₀ : Field N → AngleSlot (subGrid l N 0) → ℝ}

lemma ScheduleAt.frames (h : ScheduleAt p Y β T d J U) (g : Gauges p U B q d)
    (v : InFrame p (J 0) v₀) (a : i ≤ d) :
    InFrame p (J i) (follow p B v₀ i) := by
  induction i with
  | zero => exact v
  | succ i ih =>
    have t := ih (Nat.le_of_succ_le a)
    have b := (g i a).1
    have r {W} (e : InPatch p W) : InPatch p (view p (follow p B v₀ i) W) :=
      ⟨_,t.stays _ e,rfl⟩
    refine ⟨fun _ e => b.stays _ (r e),?_⟩
    intro W j
    obtain ⟨_,_,m,_⟩ := h.visits i (Nat.le_of_succ_le a)
    have y := (h.step i a).respects (m.small W j) (r j) (t.matchAt W j)
    rw [h.join i a,Function.comp_apply]
    exact frame_join y (b.matchAt _ (r j))

theorem ScheduleAt.lift (h : ScheduleAt p Y₁ β T₁ d J U)
    (s : SingleChart p.t) (g : Gauges p U B q d)
    (c : 0 ≤ q) (a : fee p q < 1) :
    ∃ V, InFrame p T₁ (V d) ∧ Steps p V B q d := by
  obtain ⟨_,_,start,_⟩ := h.visits 0 (Nat.zero_le _)
  obtain ⟨X,w,r⟩ := start.analytic
  obtain ⟨v,e,b⟩ := fields_from_rows s r
  have k := h.frames g e le_rfl
  rw [← suffix_end (h.visits d le_rfl)] at k
  let D : Atlas l N := Function.update (fun _ _ _ _ => 0) 0 X
  have u : D 0 = X := Function.update_self ..
  refine ⟨_,k,c,a,⟨D,?_,e.stays,?_⟩,fun _ z => h.travels g z,fun _ _ _ _ => rfl⟩
  · intro r y j
    change cost _ (D 0 r y j) ≤ 1
    rw [u]
    exact w r y j
  intro r y j
  change FieldSeries _ _ _ (D 0 r y j)
  rw [u]
  exact b r y j

#print axioms ScheduleAt.frames
#print axioms ScheduleAt.lift

end YMCS.Marked.XJ.Match.Compatible.LocalLift
