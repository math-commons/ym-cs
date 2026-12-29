import FluxGauge

/-!
# Uniform link interpolation for the regulator and reduction to the analytic germ
-/
set_option autoImplicit false
noncomputable section
namespace YMCS.Descent.Flux
open Torus Torus.Cells Torus.Prediction Finset
open scoped Classical
open Torus.Vacuum Torus.Vacuum.Slice
open Torus.Vacuum.Slice.ScoreRows.Propagation
open Assembly.Smoothing.MatrixData
open AnalyticHistory AnalyticHistory.Powers
open YMCS.Ward.Path YMCS.SpatialCost
variable {M : Shape} {l : ℕ+} {τ β r c b D γ J : ℝ}
    {F : Torus.Field (fine l M) → ℝ} {C : Schur.Cov (fine l M)}
    {B : Branch l M β τ F}
variable {x y : Site (fine l M)} {u v : Row M} {a a' b' : ℝ}
open Axial
variable {A : Links (fine l M) (Row M)} {V : Finset Axis}
open Marked.XJ.Match.Compatible.LocalLift
open Torus.Vacuum.Slice.Continuation.Combined.Axial (Setup)
open YMCS.Descent.First
variable {k : ℤ} {p : Setup l τ k} {Z : ℝ}

open Stokes

lemma from_branch (ht : 0 < τ) (old : Solved τ (fine l M) β C F)
    (h : Decays (Schur.step l M τ C) γ J) (pg : 0 < γ) (pj : 0 < J)
    (s : r ≤ γ/2) (f : Extension B r D) (hr : 0 ≤ r) (hd : 0 < D) :
    Decomposed B r (max 0 (initialFee r (cornerBound τ γ J r D) D)) := by
  apply install hr
  intro e
  obtain ⟨p,z,g⟩ := Flux.interpolate hr (from_faces f e)
    (fun y i => at_corners ht old h pg pj s f hr hd y i e)
  exact ⟨p,z,fun x i => (g x i).mono le_rfl
    (mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity))⟩

theorem uniform_links (ht : 0 < τ) : UniformLinks τ := by
  obtain ⟨μ,D,m,d,f⟩ := four_G ht
  obtain ⟨γ,J,g,j,h⟩ := spatial_coefficients ht
  let r := min μ (γ/2)
  have e : 0 < r := lt_min m (by positivity)
  let Z := max 0 (initialFee r (cornerBound τ γ J r D) D)
  have n : 0 ≤ Z := le_max_left _ _
  refine ⟨Z * (1 + faceStart r),0,by unfold faceStart; positivity,?_⟩
  intro l o hl _
  have t : FaceTest l τ r D := Assembly.Criterion.face_cut (min_le_left μ (γ/2)) (f l o (by omega))
  refine ⟨r,e,Real.exp (r*3)*Z + Real.exp (r*3)*Z,by positivity,?_⟩
  intro n M β C Y u B
  have old := Assembly.Inputs.solved u
  have w : Decays (Schur.step l M τ C) γ J := h (.advance (data old).1 (by omega))
  obtain ⟨P,S,a,b⟩ := from_branch ht old w g j (min_le_right μ _) (t u B) e.le d
  exact ⟨P,S,a,fun p hr => pass_links (p:=p) hr b⟩

theorem from_germ (ht : 0 < τ) (v : UniformGerms τ)
    (k : ℤ) {g R : ℝ} (hg : 0 < g) (hr : 0 < R) : FixedTorusLimit g k R :=
  clover_from_germs ht (Flux.uniform_links ht) v k hg hr

#print axioms from_branch
#print axioms uniform_links
#print axioms from_germ

end YMCS.Descent.Flux
