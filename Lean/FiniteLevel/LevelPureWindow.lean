import LevelPureBounds
/-!
# Manufacturing a compact window with its own exact two-sided bounds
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

variable {E : Branch l M β τ A} {m H D : ℝ}

def Physical (E : Branch l M β τ A) (W : Comparison.Window l M) (p t δ : ℝ) :=
  ∀ V, Small p V →
    ∀ Z : Form (Slice.bare l M τ (normalizedAction β A) V (E.center V)),
      Identifies W Z t (δ/t)

theorem actual (e : Kinetic E m H q r D) (hm : 0 < m) (hh : 0 < H)
    (f : Rooted E q α K) (z : 0 < α) (g : 0 < t) (c : 0 ≤ δ)
    (u : K*δ ≤ 1) (b : 0 < p) (y : p < q) :
    ∃ W : Comparison.Window l M, Physical E W p t δ := by
  let S : Set (Field M) := Metric.closedBall 1 p
  have v (V : Field M) (j : V ∈ S) : Small q V :=
    (small_iff (b.trans y)).mpr ((Metric.mem_closedBall.mp j).trans_lt y)
  obtain ⟨W,o⟩ := actual_domain E (isCompact_closedBall (1 : Field M) p)
    (fun V j => ⟨v V j,e.localAt V (v V j)⟩) e.matched hm hh t (δ/t)
  refine ⟨W,?_⟩
  intro V d Z
  have j : V ∈ S := Metric.mem_closedBall.mpr ((small_iff b).mp d).le
  exact o V j Z (fun X x i => (bounded_offset (f V (v V j) Z) z g c x i).trans u)

#print axioms actual

theorem Physical.fits (o : Physical E W p t δ)
    (e : Kinetic E m H q r D) (d : 0 ≤ r) (f : Rooted E q α K) (z : 0 < α)
    (g : 0 < t) (c : 0 ≤ δ) (b : p ≤ q) (i : 0 ≤ K)
    {ε : ℝ} (j : 0 ≤ ε) (log : Chord w ε) (fee : D*(K*ε) ≤ δ)
    (sm : ∀ V, Small p V → Small (min (w/2) (a/2)) (E.center V))
    (jump : ∀ {U : Field (fine l M)}, Small (a/2) U →
      ∀ {Y : Space2 l M}, (∀ j, ‖Y j‖ ≤ K*δ) → Small a (displace l M U Y.ofLp)) :
    Fits W p w a := by
  constructor
  · intro V x T tree h
    have v := small_mono x b
    obtain ⟨Z,_⟩ := (e.matched.2.2.1 V v).2
    exact physical_enter (o V x Z) (small_mono (sm V x) (min_le_left _ _))
      (e.weighted V v Z) (f V v Z) d z.le log g i j fee tree h
  intro V x T tree h
  have v := small_mono x b
  obtain ⟨Z,_⟩ := (e.matched.2.2.1 V v).2
  obtain ⟨X,k,rfl⟩ := recover (o V x Z) tree h
  exact jump (small_mono (sm V x) (min_le_right _ _))
    (Y:=offset Z t X) (bounded_offset (f V v Z) z g c k)

#print axioms Physical.fits

end YMCS.Level.PureGuard
