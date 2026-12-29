import DepthConvex
import CenteredCharge
set_option autoImplicit false
open Matrix Filter Topology Finset
open scoped ContDiff ComplexConjugate Classical
namespace YMCS.Torus.Vacuum.Slice.Continuation
noncomputable section
open Cells Schur.Estimate LatticePaths Prediction Germ Stationary
open YMCS.Ward.Path YMCS.HighForm.Series
open YMCS.AbsoluteSeries YMCS.AbsoluteComposition YMCS.Evaluation YMCS.MeanSeries
open YMCS.SpatialCost YMCS.RowSubstitution YMCS.ImplicitRows ScoreRows
open YMCS.SeriesGradient
open ScoreRows.Propagation YMCS.Degrees YMCS.ClassicalTail
open Propagation.Assembly Propagation.Assembly.Moving
open YMCS.AnalyticHistory Conversion
open Comparison Comparison.Window
open MeasureTheory Angular
open Forest (Profile LawIndex component)
open Propagation.Assembly.Moving.Sequence (Level Prefix Coupled Sub)
open YMCS.Ward YMCS.Vertices
open Propagation.Assembly.Moving.Sequence
open Retained
open Forest (Tall count)
namespace Combined.Axial
open Real
variable {l : ℕ+} {τ F D V a : ℝ} {k : ℤ} {M : Shape} {n : ℕ} {p : Setup l τ k}

open Forest.Repeated
namespace RegularCover

variable {N : Shape} {γ K μ σ T T₀ T₁ T₂ x y z : ℝ}
  {Q : ℕ → (ℕ → Level) → Prop}

variable {G H : Shape} {m : ℕ+} {B : ℝ} {j : ℕ}
variable {A C E b d ρ : ℝ} {u : Comparison.Budget}

variable {D' C' : ℝ} {m₀ : ℕ}

open Smoothing.MatrixData RootGauge YMCS.SignedCover.TiltDisk
variable {H₀ : ℕ} {P : ℝ} {J J' : Laws M} {X X' : CoreRows M}
open YMCS.OutputRow
open TwoFields.Coarse (trimRows highPrice)
open Metric
variable {S S' : YMCS.AnalyticHistory.Map (fine l M) M}
    {g g' : Change l M} {x y : YMCS.AnalyticHistory.Family M}
    {a b₁ u₁ : YMCS.AnalyticHistory.Family (fine l M)} {m : ℕ}
    {R L ε δ η B₀ : ℝ}

lemma Physical.accounts (u : Physical p n M F S g) (hF : 0 < F) :
    Accessible S p.t ∧ Supplies p.s₂.disk.data.pos (p.t/2) p.T p.L S g ∧
    ∃ det, HighPart p.s₂.disk.data.pos p.t p.T (p.C₂/F) det g := by
  cases u with
  | @intro β C A S g _ B T stage ok cut temp bill data =>
    obtain ⟨G₁,G₂,G₀,V,L,H₀,H₂,Λ,C₁,w,pt,ht,_,hl,eq,k,le,a,b,c,lift,_,_,d,rfl⟩ := data
    have o := Inputs.solved stage
    refine ⟨access pt ht o a lift,joint_supply pt ht o a b c lift hl eq k le w d.1 d.2,
      H₀+H₂,?_⟩
    have j := high_part pt ht o a b c lift hl eq k le w (H₀+H₂)
    rw [bill,temp,inv_pow,Real.sq_sqrt hF.le,← div_eq_mul_inv] at j
    exact j

lemma Physical.propagates (u : Physical p n M F S g) (hF : 0 < F)
    (a₁ : Live p D a) : ∃ B, Live p B (S.run a) := by
  obtain ⟨E,i⟩ := a₁.2
  obtain ⟨H,e⟩ := (u.accounts hF).1 E
  have inv := e.transport i
  let f := fun x => cost (weights p.s₂.disk.data.pos M x) (S.run a x)
  obtain ⟨B,b⟩ := (Set.finite_range f).bddAbove
  exact ⟨B,⟨fun x => b (Set.mem_range_self x),fun x => by
    rw [fromRow]; exact Scalar.centered_trim _,inv.germ⟩,H,inv⟩

lemma Physical.correction (u : Physical p n M F S g) (hF : 0 < F)
    (a₁ : Live p p.T a) : Live p (p.L+1) (g a).rows := by
  obtain ⟨D,b⟩ := a₁.2
  obtain ⟨E,_,z,k⟩ := (u.accounts hF).2.1 a a₁.1.1 D b
  exact ⟨z.proof.1,E,k⟩

lemma Physical.high (u : Physical p n M F S g) (hF : 0 < F) :
    ∃ det : YMCS.AnalyticHistory.Family M, ∀ a, Live p p.T a →
      ∃ y, Live p (p.C₂/F) y ∧
      capValue p (g a).rows = capValue p (trimRows det) + capValue p y := by
  obtain ⟨_,_,det,r⟩ := u.accounts hF
  refine ⟨det,?_⟩
  intro a ha
  obtain ⟨D,q⟩ := ha.2
  obtain ⟨Y,z,⟨E,e⟩,s⟩ := r a ha.1.1 D q
  refine ⟨trimRows Y,⟨⟨fun i => (YMCS.AnalyticHistory.no_loss _ _).trans (z i),
    fun i => Scalar.centered_trim _,e.germ⟩,E,e⟩,?_⟩
  ext v
  have hv := unit_box (v.property.trans (smaller p).le)
  change sumAt (g a).rows v.val = sumAt (trimRows det) v.val + sumAt (trimRows Y) v.val
  have w := s 0 (fun _ => by simp)
  have z₀ : sumAt (g a).rows 0 = 0 := by simp only [sumAt,(u.correction hF ha).1.2.1,sum_const_zero]
  rw [z₀,add_zero] at w
  have h := s _ hv
  rw [w] at h
  rw [read_trim _ hv,read_trim _ hv]
  linear_combination h

lemma Physical.difference (u : Physical p n M F S g) (hF : 0 < F)
    (a₁ : Live p p.T a) (b : Live p p.T b₁) :
    capValue p (g a).rows - capValue p (g b₁).rows ∈ attainable p M (2*p.C₂/F) := by
  obtain ⟨_,r⟩ := u.high hF
  obtain ⟨x,i,f⟩ := r _ a₁
  obtain ⟨y,j,k⟩ := r _ b
  rw [two_mul,add_div]
  exact ⟨_,i.sub j,by rw [cap_sub,f,k,add_sub_add_left_eq_sub]⟩

end RegularCover
end Combined.Axial
end
end YMCS.Torus.Vacuum.Slice.Continuation
