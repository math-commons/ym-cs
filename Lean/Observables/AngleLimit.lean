import AngleShrink

/-!
# Uniform analytic germs for every admissible representative
-/
set_option autoImplicit false
noncomputable section
namespace YMCS.Descent.Chart
open Torus Torus.Cells Finset Filter Topology
open scoped Classical ContDiff
open Torus.Vacuum Torus.Vacuum.Slice Torus.Vacuum.Germ
open Torus.Vacuum.Slice.ScoreRows.Propagation
open Assembly.Smoothing Assembly.Smoothing.MatrixData Assembly.Moving
open AnalyticHistory AnalyticHistory.Powers
open YMCS.Ward.Path YMCS.SpatialCost
open YMCS.Marked.XJ.Match.Compatible.LocalLift
open Marked.XJ.Match.Compatible
open AbsoluteComposition AbsoluteSeries RowSubstitution SeriesGradient Degrees
open Stokes First
variable {M : Shape} {l : ℕ+} {τ β r a b c Z μ δ t : ℝ}
    {F : Torus.Field (fine l M) → ℝ} {C : Schur.Cov (fine l M)}
    {B : Branch l M β τ F} {P : Potential l M} {S : EdgeRows l M}
open ScoreRows Torus.Vacuum.Slice.Continuation MeanSeries Evaluation
open ImplicitRows
variable {d r₀ Z₀ t₀ : ℝ} {Y : Displacement l M}
variable {G W : AnglesAt l M} {ρ : ℝ}

lemma shrink_priced {hr : 0 ≤ r} (v : Wide hr δ B P W) (h : r ≤ μ) (u : r ≤ 1)
    (q : Representative B P S μ (Z/l.val)) (p : 0 < δ) (m : 0 < ρ) (b : ρ ≤ δ)
    (e : ρ ≤ δ^2 / (l.val * Real.exp 3)) :
    PricedAngles l M r hr (chartFee Z/l.val) (shrink δ ρ S W) := by
  have j : Real.exp 3 * (ρ/δ^2) ≤ 1/(l.val:ℝ) := by
    refine (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right e (sq_nonneg _))
      (Real.exp_pos 3).le).trans_eq ?_
    field_simp
  intro i
  refine (price_at_parent hr u _ _).trans ((mul_le_mul_of_nonneg_left
    (shrink_cost v h q p m b i) (Real.exp_pos 3).le).trans ?_)
  rw [mul_add,chartFee,add_div,← mul_div_assoc]
  exact add_le_add le_rfl j

theorem uniform_germs (ht : 0 < τ) : UniformGerms τ := by
  intro l Z μ _ _ hz hm _ cen
  obtain ⟨r₀,h₀,t₀,Z₀,ht₀,_,s⟩ := cen
  obtain ⟨a,ha,turns⟩ := turn_disk
  obtain ⟨d,δ,hd,p,sd,hδ,g,f⟩ := common_size ha t₀ Z₀ (gaugeSize l μ (Z/l.val)) ht₀
  refine ⟨min 1 (min μ r₀),lt_min one_pos (lt_min hm h₀),?_⟩
  intro r _ hr
  obtain ⟨u,h⟩ := le_min_iff.mp hr
  obtain ⟨hμ,v⟩ := le_min_iff.mp h
  refine ⟨min δ (δ^2/(l.val*Real.exp 3)),by positivity,?_⟩
  intro t pt b hr' n M β C F st B P S q
  obtain ⟨Y,y,c⟩ := s st B
  obtain ⟨V,z⟩ := raw_series hr' h₀ v y c ht₀ hd p sd f
  obtain ⟨W,w⟩ := wide_series hr' hμ ha turns (by positivity) q z hδ g
  obtain ⟨b₁,b₂⟩ := le_min_iff.mp ((half_le_self pt.le).trans b)
  have old := Assembly.Inputs.solved st
  have read := shrink_follows w old ht q hδ (half_pos pt) b₁
  exact ⟨_,shrink_priced w hμ u q hδ (half_pos pt) b₁ b₂,
    read.zero,read.derivative (half_pos pt) old ht q,read.matching pt⟩

#print axioms shrink_priced
#print axioms uniform_germs

end YMCS.Descent.Chart
