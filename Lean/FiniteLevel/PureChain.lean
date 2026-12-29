import PureFamily
/-!
# Volume-independent curl transport through all actual stationary derivatives
-/
set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical ComplexConjugate
namespace YMCS.Pure

open YMCS YMCS.Descent
open Filter Topology Finset Torus Torus.Cells Torus.Vacuum Torus.Vacuum.Slice
open Torus.Vacuum.Slice.ScoreRows Torus.Vacuum.Slice.ScoreRows.Propagation
open Conversion Assembly Assembly.Inputs Assembly.Moving Assembly.Criterion Assembly.Smoothing.MatrixData
open YMCS.ImplicitRows YMCS.SpatialCost YMCS.RowSubstitution
open scoped Classical
variable {l : ℕ+} {M N : Shape}
    {β τ ρ r a K R D D₀ δ σ b J L₀ t : ℝ}
    {h : 0 < r} {ha : 0 < a}
    {C : Schur.Cov (fine l M)} {F : Torus.Field (fine l M) → ℝ}
    {n : ℕ}



open YMCS.Ward.Path YMCS.AnalyticHistory YMCS.AnalyticHistory.Powers
open YMCS.Descent.First YMCS.Marked.XJ.Match.Compatible
open YMCS.Marked.XJ.Match.Compatible.LocalLift
open YMCS.Torus.Vacuum.Slice.Continuation.Combined.Axial
variable {k : ℤ} {p : Setup l τ k} {μ : ℝ} {B : Branch l M β τ F}
  {X : Site M → ℝ} {U V G : ℝ}

inductive Chain (l : ℕ+) (τ : ℝ) (X : Site M → ℝ) (v : Row M) :
    ℕ → {N : Shape} → (Site N → ℝ) → Row N → Prop where
  | start : Chain l τ X v 0 X v
  | step {N : Shape} {U : Site N → ℝ} {w : Row N} {j n : ℕ} {β : ℝ}
    {C : Schur.Cov (fine l N)} {F : Torus.Field (fine l N) → ℝ}
    (old : Chain l τ X v j U w)
    (h : Assembly.Inputs.Stage l τ n (fine l N) β C F)
    (B : Branch l N β τ F) :
      Chain l τ X v (j+1) (U ∘ parent l N) (liftAt B w)

lemma combine {s t : ℝ} (e : 0 ≤ t) (y : s+2*G*t ≤ U/r) (w : t ≤ V/r/2^n) (l : ℕ+) :
    let u := (s+G*t)/(l.val:ℝ)^2
    let v := t/2/(l.val:ℝ)^2
    0 ≤ v ∧ u+2*G*v ≤ U/(r*(l.val:ℝ)^2) ∧
      v ≤ V/(r*(l.val:ℝ)^2)/2^(n+1) := by
  dsimp only
  refine ⟨by positivity,?_,?_⟩
  · rw [← div_div]
    exact le_trans (le_of_eq (by ring)) (div_le_div_of_nonneg_right y (sq_nonneg (l.val:ℝ)))
  have h := div_le_div_of_nonneg_right (div_le_div_of_nonneg_right w (by norm_num : (0:ℝ) ≤ 2))
    (sq_nonneg (l.val:ℝ))
  exact h.trans_eq (by rw [pow_succ]; ring)

variable {v : Row M} {w : Row N} {Y : Site N → ℝ}

theorem Chain.run (s : Chain l τ X v n Y w) (a : Family p μ D G)
    (e : Soft p X) (b : Bounds X v U V) (y : 0 ≤ V) :
    Soft p Y ∧ ∃ u t : ℝ, Bounds Y w u t ∧ 0 ≤ t ∧
      u + 2*G*t ≤ (U+2*G*V) / ((l.val:ℝ)^2)^n ∧ t ≤ V / ((l.val:ℝ)^2)^n / 2^n := by
  induction s with
  | start => exact ⟨e,U,V,b,y,by simp,by simp⟩
  | @step N A w j m β C F old h B ih =>
    obtain ⟨g,u,t,r,o,f,k⟩ := ih
    refine ⟨g.pull,_,_,a.propagate r g h B o,?_⟩
    rw [pow_succ ((l.val:ℝ)^2)]
    exact combine o f k l

#print axioms combine
#print axioms Chain.run

end YMCS.Pure
