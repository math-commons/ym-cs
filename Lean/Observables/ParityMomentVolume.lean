import ParityMomentBox
/-!
# Bounding the mixed phase variation by the number of source rows
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.XJ.Match.Compatible
open Torus Torus.Vacuum Torus.Cells Torus.Vacuum.Slice
open Torus.Vacuum.Slice.Continuation Torus.Vacuum.Comparison
open YMCS.Torus.Vacuum.Slice.Continuation.Combined.Axial
open YMCS.Torus.Vacuum.Slice.Continuation.Combined.Axial.RegularCover
open YMCS.MarkedIntegral (Bounded)
open YMCS.Ward.Path YMCS.AbsoluteSeries YMCS.AbsoluteComposition YMCS.Evaluation
open YMCS.HighForm.Series Real
open YMCS.SignedCover.TiltDisk

namespace Carry
variable {l : ℕ+} {τ : ℝ} {p : Setup l τ 1}
open Cluster PairStep PairStep.Inherited YMCS.Curvature.Scales
variable {r : Rule p} {X : Locations 2} {z ρ : ℝ} {initial : Frame r X z → Prop}
  {P : Controls} {s : Sample} {h : History 1 P z s}
open YMCS.Curvature.Block YMCS.Curvature.Block.Matching
open Torus.ParityClover.Bare
local notation "Roll" => YMCS.Curvature.Block.Route
open Torus.Prediction
open Torus.Vacuum.Slice.ScoreRows.Propagation.Assembly.Moving
open Torus.ParityClover
variable {N : Shape} {α : ℝ}
open Torus.WilsonLoop.Marked Torus.WilsonLoop.Marked.Ball
open ScoreRows
open Torus.WilsonLoop.Marked.Ray
open ScoreRows.Propagation
namespace Retained
variable {s : PairStep 1} {a : Inherited s} (v : Resolution a)
    {C : Schur.Cov (Cells.fine s.l s.M)} (old : Solved s.τ _ s.β C s.A)
    (ht : 0 < s.τ) (T : CoreForm s.E s.p.t 0)
    (u : AngleSlot s.M → ℝ) (Y : Modes s.l s.M) (i : Fin 2)

open YMCS.Curvature.Jet Torus.ParityClover.Flow
variable (hu : disk (atLow u)) (hy : Y ∈ Gibbs.box (Free s.l s.M) (s.p.ε/s.ε))
    {b : ℝ} (a₀ : s.TestField i (s.φ i) b)

open YMCS.Degrees PairStep.Inherited.Resolution
variable (d : Propagation.Box u)

open Phase
variable {p₀ : PairStep.Split a} (q : p₀.Terms) (shared : q.Shared)
    {f g h : Fields (Cells.fine s.l s.M) → ℝ} (e : MeasuresPhase s.laws.a h)
    (m : ReferenceLead (p₀.ref.g 0) f α) (n : ReferenceLead (p₀.ref.g 1) g α)

open YMCS.Conditioned Drift
variable (unit : ∀ j, ‖Y j‖ ≤ 1)

open TwoFields YMCS.Occurrence YMCS.SpatialCost

def phaseBox :=
  (Fintype.card (RootIndex s.l s.M):ℝ) * ((1+s.output) * v.C)

set_option maxHeartbeats 1200000 in
theorem price_bound : slopePrice v ≤ phaseBox v := by
  have h := (exp_sum v.G (f:=fun _ => 1) (fun i => by simp) v.P.t).summable.norm
  simp only [addend,YMCS.Occurrence.power,Finsupp.prod,one_pow,prod_const_one,one_mul,norm_mul] at h
  have k := Summable.tsum_le_tsum_of_inj
    (fun i : Drift.Index s.l s.M => i.val) Subtype.val_injective
    (by intros; exact mul_nonneg (norm_nonneg _) (norm_nonneg _))
    (by intro; exact le_rfl) (Drift.majorant_sum (G:=v.G) (ε:=v.P.t)) h
  refine k.trans ?_
  rw [h.tsum_prod,tsum_fintype,phaseBox,← nsmul_eq_mul,← card_univ,← sum_const]
  apply sum_le_sum
  intro j _
  dsimp only
  rw [tsum_mul_left]
  have t : 0 < s.output := by
    have c := s.scale
    exact pos_of_mul_pos_left (zero_lt_one.trans_eq c.symm) (sq_nonneg _)
  have e : ‖((v.P.t^surplus j:ℝ):ℂ)⁻¹‖ ≤ 1+s.output := by
    rw [norm_inv,Complex.norm_real,Real.norm_of_nonneg (pow_nonneg v.P.tp.le _),v.temp]
    cases j with
    | inl i =>
      change (s.ε^2)⁻¹ ≤ _
      rw [eq_inv_of_mul_eq_one_right s.scale,inv_inv]
      exact le_add_of_nonneg_left zero_le_one
    | inr i =>
      change (s.ε^0)⁻¹ ≤ _
      rw [pow_zero,inv_one]
      exact le_add_of_nonneg_right t.le
  let r := TwoFields.toll s.p.s₂ (TwoFields.corners s.l s.M) j
  have m (k) : ‖AbsoluteSeries.entry k (v.G j)‖ ≤ r.val k * ‖AbsoluteSeries.entry k (v.G j)‖ :=
    le_mul_of_one_le_left (norm_nonneg _) (r.unit k)
  have x := SpatialCost.converges r (v.G j)
  have n := (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) m x).tsum_le_tsum m x
  exact mul_le_mul e (n.trans (v.anchor.price j)) (tsum_nonneg fun _ => norm_nonneg _)
    (by positivity)

#print axioms price_bound
end Retained
end Carry
end YMCS.Marked.XJ.Match.Compatible
end
