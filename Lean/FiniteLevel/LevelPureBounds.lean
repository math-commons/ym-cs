import LevelPureFiber
/-!
# Uniform entry and return tests using the same physical fibers
-/
set_option autoImplicit false
noncomputable section
open Finset Filter Real MeasureTheory
open scoped Classical Topology Matrix.Norms.L2Operator
namespace YMCS.Level.PureGuard
open YMCS.Torus YMCS.Torus.Vacuum Comparison Cells Forest Slice Prediction
open Slice.Continuation ScoreRows ScoreRows.Propagation Assembly
open YMCS.Ward.Path YMCS.HighForm.Series
open YMCS.Level.Noise
variable {l : ℕ+} {M : Shape} {τ β r q a u s p α K t δ w : ℝ}
  {W : Comparison.Window l M} {A : Field (fine l M) → ℝ}
  {V : Field M} {U : Field (fine l M)}
  {Z : Form (Slice.bare l M τ A V U)}

def Fits (W : Comparison.Window l M) (p w a : ℝ) :=
  Captures W p w ∧
    ∀ V, Small p V → ∀ T : Field (fine l M), OnTree l M T → (T,V) ∈ W.region → Small a T

theorem Fits.back (fit : Fits W p w a) (frames : SmallFrames p s M) : ReturnBound W s a := by
  intro U V y h
  have e : (project l M U,V) ∈ W.region := by
    by_contra z
    have x := Set.indicator_of_notMem z (fun _ => (1:ℝ))
    exact zero_ne_one (x.symm.trans y)
  obtain ⟨g,i⟩ := frames V h
  have k := (W.frames g _ _ (on_project l M U)).mpr e
  have j := fit.2 _ i _ (rotate_tree (on_project l M U) g) k
  refine ⟨expand l M g * frame l M U,?_⟩
  have eq : rotate (expand l M g * frame l M U) U =
      rotate (expand l M g) (project l M U) := by
    funext e
    simp [project,rotate,_root_.mul_inv_rev,mul_assoc]
  rwa [eq]

theorem sizes (l : ℕ+) (hp : 0 < p) (hw : 0 < w) :
    ∃ (m : ℕ) (e : ℝ), 0 < e ∧ ∀ s, 0 < s → s ≤ e →
    ∃ r, 0 < r ∧ r < s ∧ ∀ {M : Shape} {W : Comparison.Window l M} {a : ℝ},
      Tall m M → Fits W p w a → s ≤ (4*a)^2/2 →
        ∃ g : Screen l M, Regular g r ∧ g.small = Noise.region (fine l M) r ∧
          g.large = Noise.region (fine l M) s ∧ g.beyond = Noise.region (fine l M) ((4*a)^2/2) ∧
          g.accept = event W s := by
  obtain ⟨m₁,e,x,b⟩ := GaugeCover.input p hp
  obtain ⟨m₂,c,y,f⟩ := capture_threshold l hp hw
  refine ⟨max m₁ m₂,e,x,?_⟩
  intro s hs h
  obtain ⟨r,u,v,d,j⟩ := Noise.lower l hs y
  refine ⟨r,u,v,?_⟩
  intro M W a m z i
  have fr : SmallFrames p s M :=
    fun V q => b M (fun k => (le_max_left _ _).trans (m k)) V
      (fun x i j => (q x i j).trans h)
  have g := f (fun k => (le_max_right _ _).trans (m k)) z.1
  exact screen (shrink g d.le) v.le j.le i (z.back fr)

#print axioms Fits.back
#print axioms sizes

end YMCS.Level.PureGuard
