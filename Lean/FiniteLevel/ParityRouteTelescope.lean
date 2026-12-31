import ParityRouteCondition
import ParityGaussianCarry
/-!
# The centered first variation along a whole Gaussian route

At two successive scales the value removed at the first identity
reappears exactly once. The terminal law is retained at arbitrary depth.
-/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped Classical ENNReal
namespace YMCS.Curvature.Block.Matching
variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]

namespace ResponseState
variable (s : ResponseState E) (K : Stage E F) (J : Stage F G)

theorem congr_average {μ ν : Average E} (e : μ.Agrees ν) :
    s.response μ = s.response ν := by
  rw [response,response,e.third s.h s.x s.y,e.cov s.h s.xy,e.cov s.x s.hy,
    e.cov s.y s.hx,e s.hxy]

theorem two_increments :
    s.increment (K.compose J) = s.increment K + (s.advance K).increment J :=
  s.step K (J.law 0)

theorem two_remaining (μ : Average G) :
    (s.advance (K.compose J)).response μ = ((s.advance K).advance J).response μ := by
  have a := s.step (K.compose J) μ
  have b := s.step K (J.lift μ)
  rw [s.two_increments] at a
  rw [(s.advance K).step J] at b
  rw [add_assoc] at a
  exact add_left_cancel (add_left_cancel (a.symm.trans b))

theorem two_bare {h f g : E → ℝ} (c : Poly h) (a : Poly f) (b : Poly g) :
    let T := K.triple h f g
    (K.compose J).triple h f g 0 =
      T 0 + (J.triple (K.mean h) (K.mean f) (K.mean g) 0 +
        J.pair (K.mean h) (fun y => K.pair f g y - K.pair f g 0) 0 +
        J.pair (K.mean f) (K.pair h g) 0 +
        J.pair (K.mean g) (K.pair h f) 0 +
        J.mean (fun y => T y - T 0) 0) := by
  have m : K.mean (fun _ => 0) = fun _ => 0 := funext fun y => (K.law y).const _
  have d (y) : (start c a b).raw K y = K.triple h f g y :=
    start_response c a b (K.law y)
  have e := (start c a b).two_increments K J
  rw [increment,raw,start_response,increment,d,increment,raw,response] at e
  simp only [advance,increment,d] at e
  simp only [connected,start,m,zero_add] at e
  exact e

#print axioms two_increments
#print axioms two_remaining
#print axioms two_bare
end ResponseState
end YMCS.Curvature.Block.Matching
end

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped Classical
namespace YMCS.Curvature.Block.Route
open YMCS.Torus YMCS.Torus.Cells YMCS.Torus.Vacuum YMCS.Torus.Vacuum.Slice
open YMCS.Torus.Prediction
open YMCS.Ward.Path YMCS.HighForm.Series
open Matching
variable {M : Shape} {l : ℕ+} {β τ : ℝ}
variable {C : Schur.Cov (fine l M)} {A : YMCS.Torus.Field (fine l M) → ℝ}
variable (B : Branch l M β τ A)
variable (old : Solved τ (fine l M) β C A) (ht : 0 < τ)
variable (W : Form (Slice.bare l M τ (normalizedAction β A) 1 1))
variable (r : Route M (β/l.val) (Schur.step l M τ C))
variable {N : Shape} {b : ℝ} {c : Schur.Cov N}

theorem step_response (s : ResponseState (Fields (fine l M))) :
    s.response (move B old ht W r).realLaw =
      s.increment (condition B W) + (s.advance (condition B W)).response r.realLaw :=
  (s.congr_average (disintegrate B old ht W r)).trans (s.step _ _)

/-- The ordered local increments and the terminal remainder. -/
def ledger : {N : Shape} → {b : ℝ} → {c : Schur.Cov N} →
    Route N b c → ResponseState (Fields N) → List ℝ × ℝ
  | _,_,_,.finish h,s => ([],s.response (finish h).realLaw)
  | _,_,_,.move B _ _ W next,s =>
    let u := condition B W
    let rest := ledger next (s.advance u)
    (s.increment u :: rest.1,rest.2)

theorem ledger_sum (R : Route N b c) (s : ResponseState (Fields N)) :
    s.response R.realLaw = (R.ledger s).1.sum + (R.ledger s).2 := by
  induction R with
  | finish => simp [ledger]
  | move B old ht W next ih =>
    rw [step_response,ih]
    simp only [ledger,List.sum_cons,add_assoc]

theorem third_sum (R : Route N b c) {h f g : Fields N → ℝ}
    (u : Poly h) (a : Poly f) (d : Poly g) :
    let q := R.ledger (ResponseState.start u a d)
    R.realLaw.third h f g = q.1.sum + q.2 :=
  (ResponseState.start_response u a d _).symm.trans (R.ledger_sum _)

#print axioms step_response
#print axioms ledger_sum
#print axioms third_sum
end YMCS.Curvature.Block.Route
end
