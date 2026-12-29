import LevelTubeDisk
/-!
# Angular room first, then the face cutoff and return time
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
open Slice.Continuation.Combined.Axial Smoothing.MatrixData
variable {h b ε η : ℝ} {n d : ℕ}

structure Interior (P : Plan l τ) (a h : ℝ) : Prop where
  pos : 0 < h
  core : Inside h (P.q/2)
  links : Inside h a
  regular : ∃ q, Stable q ∧ Inside h q
  center : Contracts P h

theorem interiors (P : Plan l τ) (hl : 2 ≤ l.val) (ht : 0 < τ) (j : Gentle l τ)
    (ha : 0 < a) : ∃ h₀, 0 < h₀ ∧ ∀ h, 0 < h → h ≤ h₀ → Interior P a h := by
  obtain ⟨r,pr,f⟩ := contracts P hl ht j
  obtain ⟨q,pq,g⟩ := stable
  obtain ⟨e,u,b⟩ := inside (lt_min (half_pos P.core.pos) (lt_min ha pq))
  refine ⟨min r e,lt_min pr u,?_⟩
  intro h ph le
  obtain ⟨hr,he⟩ := le_min_iff.mp le
  refine ⟨ph,fun {_ _} x => small_mono (b (x.trans he)) (min_le_left _ _),
    fun {_ _} x => small_mono (b (x.trans he))
      ((min_le_right _ _).trans (min_le_left _ _)),
    ⟨q,g,fun {_ _} x => small_mono (b (x.trans he))
      ((min_le_right _ _).trans (min_le_right _ _))⟩,?_⟩
  intro M β C A n G F B E old k x i e'
  exact f old (F:=F) (B:=B) k i (e'.trans hr)

def Covers (m : ℕ) (s h : ℝ) : Prop :=
  ∀ M, Tall m M → Noise.region M s ⊆ tube M (h/2)

theorem covers (z : 0 < h) (ha : 0 < a) :
    ∃ (m : ℕ) (e : ℝ), 0 < e ∧ ∀ s, 0 < s → s ≤ e →
      s ≤ (4*a)^2/2 ∧ Covers m s h ∧ ∃ d, 0 < d ∧ Reaches h s d := by
  obtain ⟨p,hp,c⟩ := from_link (half_pos z)
  obtain ⟨m,e,x,b⟩ := GaugeCover.input p hp
  refine ⟨m,min e ((4*a)^2/2),by positivity,?_⟩
  intro s hs y
  obtain ⟨se,k⟩ := le_min_iff.mp y
  refine ⟨k,?_,travel h hs⟩
  intro M i V j
  obtain ⟨g,u⟩ := b M i V (fun x i k => (j x i k).trans se)
  exact (tube_gauge g V).mp (tube_small (c u).1.le (c u).2.1)

#print axioms interiors
#print axioms covers

end YMCS.Level.PureGuard
