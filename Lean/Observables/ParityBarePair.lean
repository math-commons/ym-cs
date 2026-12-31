import ParityBareFields
/-!
# Joint chart and first physical scale for the bare marks

F is the output inverse coupling, and x is d in units of the output mesh.
Both powers of the blocking ratio are explicit.
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Torus.ParityClover.Bare
open Vacuum Vacuum.Slice Vacuum.Slice.Continuation
open YMCS.AbsoluteSeries YMCS.AbsoluteComposition YMCS.Evaluation YMCS.MeanSeries
open YMCS.Ward.Path YMCS.SpatialCost YMCS.RowSubstitution
variable {N : Shape} {β a r t b d : ℝ}

open YMCS.Marked.XJ.Match.Compatible YMCS.MarkedIntegral
open Vacuum.Slice.Continuation.Combined.Axial
open Vacuum.Slice.Continuation.Combined.Axial.RegularCover
variable {l : ℕ+} {τ : ℝ} {k : ℤ} (p : Setup l τ k)


theorem chart (m : ℕ+) (e : Fin 2 → Label) (q : Fin 2 → Site N)
    (ha : 0 < a) (hb : 0 < β) (hd : 0 < d) :
    ChartFields p q (fun i => field a β k m d (e i) (q i)) (fun _ => size p a β d) := by
  refine ⟨fun i => input p (e i) (q i) β,fun i => offset a β k m d (e i),?_,
    fun i => field_read p m (e i) (q i) ha hb hd⟩
  refine (mul_le_mul_of_nonneg_left (sum_le_sum fun i _ =>
    field_price p (e i) (q i) hb) (Real.exp_pos 8).le).trans_eq ?_
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]
  field_simp

def initialConstant := factor p * (l.val:ℝ)^4

lemma initial_pos : 0 < initialConstant p := mul_pos (factor_pos p) (by positivity)

theorem scale_identity (a β d : ℝ) :
    size p a β d = initialConstant p * (β/l.val) * (d / (a*l.val))^3 := by
  rw [size,initialConstant,← div_div]
  field_simp

theorem spacing {g : ℝ} (hg : 0 < g) (a d : ℝ) :
    d / (a*l.val) = d * (g/4) * (beta g a / l.val) := by
  rw [beta,← div_div]
  field_simp

theorem inherited_zero (q : Fin 1 → Site N) (w : ℝ) :
    ChartFields p q (fun _ _ => 0) (fun _ => w) := by
  refine ⟨fun _ => 0,fun _ => 0,?_,?_⟩
  · simp [zeroCost]
  intro i u hu e
  simp

#print axioms chart
#print axioms scale_identity
#print axioms spacing
#print axioms inherited_zero
end YMCS.Torus.ParityClover.Bare
end
