import LevelTubeNarrow
/-!
# The fixed cap and travel time are independent of the final high cutoff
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

structure Choice (P : Plan l τ) (a h s δ p w r : ℝ) (d m : ℕ) : Prop where
  space : Interior P a h
  inner : 0 < r
  nested : r < s
  outer : s ≤ (4*a)^2/2
  delay : 0 < d
  cover : Covers m s h
  arrive : Reaches h s d
  room : Narrow P a δ p w h d
  guard : ∀ {M : Shape} {W : Comparison.Window l M},
    Tall m M → Fits W p w a → Back W h d → Guards W a s r

theorem Interior.choose {P : Plan l τ} (hl : 2 ≤ l.val) (ht : 0 < τ) (ha : 0 < a)
    (f : Interior P a h) :
    ∃ e, 0 < e ∧ ∀ s, 0 < s → s ≤ e →
      ∃ (d : ℕ) (upper : ℝ), 0 < upper ∧ ∀ δ, 0 < δ → δ ≤ upper →
        ∃ p w r m, Choice P a h s δ p w r d m := by
  obtain ⟨m₀,e,x,b⟩ := covers f.pos ha
  refine ⟨e,x,?_⟩
  intro s hs i
  obtain ⟨eq,cov,d,y,arr⟩ := b s hs i
  obtain ⟨upper,o,j⟩ := narrow hl ht ha f d
  refine ⟨d,upper,o,?_⟩
  intro δ low high
  obtain ⟨p,w,N⟩ := j δ low high
  obtain ⟨m₁,c,z,k⟩ := capture_threshold l N.pos N.width
  obtain ⟨r,u,v,t,j⟩ := Noise.lower l hs z
  refine ⟨p,w,r,max m₀ m₁,f,u,v,eq,y,?_,arr,N,?_⟩
  · exact fun M tall => cov M (fun i => (le_max_left _ _).trans (tall i))
  intro M W m ft back
  have g := k (fun i => (le_max_right _ _).trans (m i)) ft.1
  exact screen (shrink g t.le) v.le j.le eq (back.returns y f.pos f.links)

#print axioms Interior.choose

end YMCS.Level.PureGuard
