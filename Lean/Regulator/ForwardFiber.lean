import SmallGauge
set_option autoImplicit false
open Matrix Filter Finset MeasureTheory
open scoped Topology Classical
namespace YMCS.Torus.Vacuum.Forest
open Slice
noncomputable section
open Colour Real Comparison
variable {M N : Shape} {F : Field M → ℝ} {B r C c d u D t : ℝ}
variable {W : Laws N} {X Y : Laws M}
variable {f : Test M} {S T A z R : ℝ}
open Prediction Cells Schur.Estimate LatticePaths
variable {l : ℕ+} {s ρ τ : ℝ} {k : ℤ} {n : ℕ}
variable {I J : Laws (fine l M)}
variable {H K γ : ℝ} {M' N' : Shape} {W' : Laws N'} {X' Y' : Laws M'}

open scoped Matrix.Norms.L2Operator
open YMCS.TreeQuotient (segment rev)
open YMCS.Ward.Path YMCS.HighForm.Series
open Slice.Continuation Slice.Continuation.Combined.Axial
variable {α δ L ε q a b : ℝ} {Q : Set (Field M)} {P : Window.Sweep l M}

variable {U : Field (fine l M)} {V : Field M} {W : Window l M}
  {A : Field (fine l M) → ℝ}
  {Z : Form (Slice.bare l M τ A V U)}

lemma fiber_enter (h : Identifies W Z t r) {X : Modes l M} (e : X ∈ Window.balls l M r) :
    (displaced Z t X,V) ∈ W.region := by
  rw [← h.restore_eq X]
  change _ ∈ W.fiber V
  rw [h.same]
  exact ⟨_,⟨X,e,rfl⟩,rfl⟩

lemma physical_enter (h : Identifies W Z t (δ/t)) (e : Small (q/2) U)
    (j : Moment (anchor l M) Z.op γ D)
    (f : Moment (anchor l M) (HighForm.root Z.symm) α L)
    (a : 0 ≤ γ) (b : 0 ≤ α) (log : Chord q ε)
    (ht : 0 < t) (v : 0 ≤ L) (m : 0 ≤ ε) (w : D*(L*ε) ≤ δ)
    {T : Field (fine l M)} (k : OnTree l M T) (x : Small (q/2) T) :
    (T,V) ∈ W.region := by
  let P : Window.Sweep l M := fun _ => displaced Z t
  have c : ChartRows P V t q D L :=
    ⟨_,_,Z,_,_,h.tree,e,a,b,j,f,fun _ => rfl⟩
  obtain ⟨X,y,rfl⟩ := c.cover log ht v m w k x
  exact fiber_enter h y

def Captures (W : Window l M) (s q : ℝ) :=
  ∀ V, Small s V → ∀ T, OnTree l M T → Small (q/2) T → (T,V) ∈ W.region

/-- A single uncut threshold for an arbitrary family of physical
windows. Already narrowed or saturated windows are allowed. -/
theorem capture_threshold (l : ℕ+) (y : 0 < s) (u : 0 < q) :
    ∃ (m : ℕ) (r : ℝ), 0 < r ∧
      ∀ {M : Shape} {W : Window l M}, Tall m M → Captures W s q → Forward W.cut r r := by
  let v := min s (q/4)
  have f : 0 < v := by unfold v; positivity
  obtain ⟨m,d,j,h⟩ := GaugeCover.input v f
  obtain ⟨r,a,b,c⟩ := lower_faces l (by positivity : 0 < q/4) j
  refine ⟨m,r,a,?_⟩
  intro M W height cap U V low n
  have x : LowNoise U V r := n
  obtain ⟨g,p⟩ := h M height V (fun z i t => (x.coarse low z i t).trans c.le)
  have cost : freeLimit l r r + v ≤ q/2 := by
    linarith only [b,show v ≤ q/4 from min_le_right _ _]
  have o := cap _ (small_mono p (min_le_left _ _)) _ (rotate_tree (on_project l M U) g)
    (small_mono (x.frame_small low g f p) cost)
  exact Set.indicator_of_mem ((W.frames g _ _ (on_project l M U)).mp o) (fun _ => (1:ℝ))

end
end YMCS.Torus.Vacuum.Forest
