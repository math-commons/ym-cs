import TimeSplit

/-!
# All difference quotients for functions dominated in the convex order
-/
set_option autoImplicit false
noncomputable section
open Filter Finset
open scoped Topology Classical
namespace YMCS.Marked.Stress.Time
open Torus Torus.Rigid Torus.ObservationGrid Torus.ShortTrace
open Stencil Replicas
open Torus.Bridge.Chart Real
variable {L : Period} {P : Period → ℝ} {k : ℤ}
variable {t x y z u v a b : ℝ} {n m j r : ℕ}
variable {ι : Type*} {l : Filter ι} {f g : ℝ → ℝ}
variable {A C : ι → ℝ} {N M J K : ι → ℕ} {Q : ι → Mesh 1}
variable {F G X : ℕ → ℝ} {B D Y : ι → ℕ → ℝ}

def ConvexSteps (A : ι → ℝ) (l : Filter ι) (B : ι → ℕ → ℝ) :=
  ∀ r, ∀ᶠ i in l, ∀ m, 2 ≤ m → 0 ≤ diffs A B r i m

lemma commute (A : ι → ℝ) (B : ι → ℕ → ℝ) (r : ℕ) :
    diffs A (delta A B) r = diffs A B (r+1) := by
  induction r with
  | zero => rfl
  | succ r ih => exact congrArg (delta A) ih

lemma ConvexSteps.next (b : ConvexSteps A l B) : ConvexSteps A l (delta A B) := by
  intro r
  rw [commute]
  exact b (r+1)

lemma ConvexSteps.rising (b : ConvexSteps A l B) (p : Fine A l) :
    ∀ᶠ i in l, Rising (B i) := by
  filter_upwards [b 2] with i h
  intro m u
  have y := h m u
  change 0 ≤ ((B i m - B i (m+1))/A i - (B i (m+1) - B i (m+1+1))/A i)/A i at y
  rw [← sub_div,le_div_iff₀ (p.1 i),zero_mul,le_div_iff₀ (p.1 i),zero_mul] at y
  unfold rise
  linarith

lemma split_smooth (d : Smooth (fun t => f t + g t)) (b : ∀ t, 0 < t → DifferentiableAt ℝ f t)
    (c : ∀ t, 0 < t → DifferentiableAt ℝ g t) :
    Smooth (fun t => negD f t + negD g t) := by
  intro t p
  apply (d.down t p).congr_of_eventuallyEq
  filter_upwards [lt_mem_nhds p] with x y
  simp only [negD,deriv_fun_add (b x y) (c x y)]
  ring

theorem pair_jets [l.NeBot] (p : Fine A l) (w : movingLimit A l B f)
    (v : movingLimit A l D g) (h : ConvexSteps A l B) (e : ConvexSteps A l D)
    (d : Smooth (fun s => f s + g s)) : All A l B f := by
  intro r
  induction r generalizing B D f g with
  | zero => exact w
  | succ r ih =>
    have m := h.rising p
    have n := e.rising p
    have y := ordered_limit p w m
    have z := ordered_limit p v n
    have b := split_diff y z d
    have c := split_diff z y (by simpa only [add_comm (g _) (f _)] using d)
    exact ⟨w,b,ih (lower_step p.2 p.1 m w b) (lower_step p.2 p.1 n v c)
      h.next e.next (split_smooth d b c)⟩

#print axioms commute
#print axioms ConvexSteps.next
#print axioms ConvexSteps.rising
#print axioms split_smooth
#print axioms pair_jets

end YMCS.Marked.Stress.Time
