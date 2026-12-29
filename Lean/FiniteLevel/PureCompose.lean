import PureDual
/-!
# The interval estimates include every product of actual unrotated stationary rows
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

def tangent (B : Branch l M β τ F) : Row M →ₗ[ℝ] Row (fine l M) where
  toFun := liftAt B
  map_add' x y := by
    ext i
    simp [liftAt,evaluateAt,mul_add,sum_add_distrib]
  map_smul' a v := by
    ext i
    simp [liftAt,evaluateAt,mul_sum,mul_left_comm a]

lemma begin_at (l : ℕ+) (M : Shape) (τ : ℝ) :
    Follows l τ 0 (@id (Site M)) (LinearMap.id : Row M →ₗ[ℝ] Row M) := by
  intro X v
  exact .start

theorem Follows.step {o : Site M → Site N} {P : Row N →ₗ[ℝ] Row M}
    (q : Follows l τ n o P) {j : ℕ}
    (h : Assembly.Inputs.Stage l τ j (fine l M) β C F) (B : Branch l M β τ F) :
    Follows l τ (n+1) (o ∘ parent l M) ((tangent B).comp P) := by
  intro X v
  exact .step (q X v) h B

theorem curl_prices (ht : 0 < τ) :
    ∃ L : ℝ, ∀ l : ℕ+, Odd l.val → 32 ≤ l.val → L < l.val →
      ∃ (p : Setup l τ 0) (C : ℝ), 0 < C ∧ AllStages l τ ∧
      ∀ {n : ℕ} {M N : Shape} {o : Site N → Site M} {P : Row M →ₗ[ℝ] Row N},
      Follows l τ n o P → ∀ (x : Face N) (u : Axis),
      fee p (o (feet x)) (readCurl P x) ≤ C / ((l.val:ℝ)^2)^n ∧
      fee p (o (feet x)) (readCurl P (shiftFace u x) - readCurl P x : Row M →ₗ[ℝ] ℝ) ≤
        C / ((l.val:ℝ)^2)^n / 2^n := by
  obtain ⟨Z,D,L,y⟩ := families ht
  refine ⟨L,?_⟩
  intro l h k g
  obtain ⟨c,p,μ,G,r,_⟩ := y l h k g
  let U := 2+2*Real.exp 1
  let V := U*(1+Real.exp 1)
  have t : 0 < U := by unfold U; positivity
  have a : 0 < V := by unfold V; positivity
  refine ⟨p,max (U+2*G*V) V,lt_max_of_lt_right a,c.stages,?_⟩
  intro n M N o P q x u
  have s := q.price r x u
  exact ⟨s.1.trans (div_le_div_of_nonneg_right (le_max_left _ _) (by positivity)),
    s.2.trans (div_le_div_of_nonneg_right
      (div_le_div_of_nonneg_right (le_max_right _ _) (by positivity)) (by positivity))⟩

#print axioms begin_at
#print axioms Follows.step
#print axioms curl_prices

end YMCS.Pure
