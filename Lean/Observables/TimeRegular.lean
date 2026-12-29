import TimeMonotone

/-!
# All finite differences of a normalized heat trace on a moving mesh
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

def Fine (A : ι → ℝ) (l : Filter ι) := (∀ i, 0 < A i) ∧ Tendsto A l (𝓝 0)

def Smooth (f : ℝ → ℝ) := ∀ t, 0 < t → ContDiffAt ℝ ⊤ f t

def Jets (A : ι → ℝ) (l : Filter ι) : ℕ → (ι → ℕ → ℝ) → (ℝ → ℝ) → Prop
  | 0, B, f => movingLimit A l B f
  | r+1, B, f => movingLimit A l B f ∧ (∀ t, 0 < t → DifferentiableAt ℝ f t) ∧
      Jets A l r (delta A B) (negD f)

def All (A : ι → ℝ) (l : Filter ι) (B : ι → ℕ → ℝ) (f : ℝ → ℝ) :=
  ∀ r, Jets A l r B f

lemma Smooth.down (h : Smooth f) : Smooth (negD f) := by
  intro t p
  exact ((h t p).derivWithin (m:=⊤) le_top).neg

lemma Smooth.diff (h : Smooth f) (t : ℝ) (p : 0 < t) : DifferentiableAt ℝ f t :=
  (h t p).differentiableAt (by simp)

theorem heat_smooth (h : HeatList f X) : Smooth f := by
  intro t p
  have v : AnalyticAt ℝ (continuation X) t :=
    (h.analytic _ (show (t:ℂ) ∈ rightPlane from p)).restrictScalars
  have e : ContDiffAt ℝ ⊤ (fun u : ℝ => (continuation X u).re) t :=
    Complex.reCLM.contDiff.contDiffAt.comp t
      (v.contDiffAt.comp t Complex.ofRealCLM.contDiff.contDiffAt)
  have d : (continuation X ↑t).re ≠ 0 := by
    rw [h.read p,Complex.ofReal_re]
    exact (exp_pos _).ne'
  apply (e.log d).congr_of_eventuallyEq
  filter_upwards [lt_mem_nhds p] with u i
  rw [h.read i,Complex.ofReal_re,log_exp]

theorem complete (a : Fine A l) (e : ∀ᶠ i in l, Positive (B i))
    (w : movingLimit A l B f) (d : Smooth f) : All A l B f := by
  intro r
  induction r generalizing B f with
  | zero => exact w
  | succ r ih =>
    refine ⟨w,d.diff,ih (e.mono fun i h => h.next (a.1 i)) ?_ d.down⟩
    exact lower_step a.2 a.1 (e.mono fun _ h => h.convex) w d.diff

#print axioms Smooth.down
#print axioms Smooth.diff
#print axioms heat_smooth
#print axioms complete

end YMCS.Marked.Stress.Time
