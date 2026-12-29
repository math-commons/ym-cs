import SignedFiveSeveral
/-! Intersect the local good events at every mark. A shared field appears only once. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.Shell.LocalPhase
open Torus Torus.Rigid Cyclic Stencil Replicas
open Torus.Bridge.Chart Torus.Vacuum Torus.Vacuum.Comparison
open Unpaired LinkRP
variable {N : Shape} {β : ℝ} {k : ℤ} {L : Period}
variable {r m : ℕ} {F G : Field N → ℂ}

variable {n i : ℕ} {v u B C δ : ℝ} {f : Probe}
variable {x : Fin n → Site N} {s : Fin n → Probe} {t : Fin n → ℝ}
variable {A : Fin n → Field N → ℂ}

def screen (v : ℝ) (F : Field N → ℂ) := (alarm N 6 v)ᶜ.indicator F

lemma screen_diff (v : ℝ) (F : Field N → ℂ) : F - screen v F = cutTest 6 v F := by
  funext U
  by_cases a : U ∈ alarm N 6 v <;> simp [a,cutTest,screen]

lemma Box.screened (h : Box 7 F) (v : ℝ) : Box 7 (screen v F) := by
  refine ⟨h.meas.indicator (alarm_meas _ _ _).compl,?_,?_⟩
  · intro U
    by_cases d : U ∈ alarm N 6 v
    · simp [screen,d]
    simpa [screen,d] using h.small U
  have a : screen v F = F - cutTest 6 v F := by rw [← screen_diff,sub_sub_cancel]
  intro U V e
  rw [a,Pi.sub_apply,Pi.sub_apply,h.localize _ _ e,(h.cut (m:=6) le_rfl v).localize _ _ e]

def allowed (x : Fin n → Site N) (v : ℝ) : Set (Field N) :=
  {U | ∀ j, slide (x j-pivot N) U ∉ alarm N 6 v}

lemma allowed_meas (x : Fin n → Site N) (v : ℝ) : MeasurableSet (allowed x v) := by
  rw [allowed,Set.setOf_forall]
  exact MeasurableSet.iInter fun j => (alarm_meas _ _ _).compl.preimage (slide_law _).measurable

lemma restrict_array (x : Fin n → Site N) (v : ℝ) (A : Fin n → Field N → ℂ) :
    (allowed x v).indicator (scatter x A) = scatter x (fun j => screen v (A j)) := by
  funext U
  by_cases e : U ∈ allowed x v
  · rw [Set.indicator_of_mem e]
    exact prod_congr rfl fun j _ => (Set.indicator_of_mem (Set.mem_compl (e j)) _).symm
  rw [Set.indicator_of_notMem e]
  change ¬ ∀ j, slide (x j-pivot N) U ∉ alarm N 6 v at e
  push Not at e
  obtain ⟨j,b⟩ := e
  exact (prod_eq_zero (mem_univ j) (by simp [screen,b])).symm

lemma Products.discard (q : Products β k N n B) (x : Fin n → Site N)
    (h : ∀ j, Box 7 (A j)) (d : 0 ≤ v) :
    ‖expectation β k (scatter x A) - expectation β k ((allowed x v).indicator (scatter x A))‖ ≤
      n * jointPrice n B β v := by
  rw [restrict_array]
  exact q.replace x h (fun j => (h j).screened _) (fun j => by
    rw [screen_diff]; exact (h j).cut le_rfl _) (fun j => by rw [screen_diff]; exact cut_rare _ _ _) d

end YMCS.Marked.Shell.LocalPhase
end
