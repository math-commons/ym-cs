import ParityTailRoute
/-!
# Applying the depth-uniform curl price to a localized input
-/
set_option autoImplicit false
noncomputable section
open Filter Finset
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.XJ.Match.Compatible.Carry
open Torus Torus.Cells Torus.Vacuum Torus.Vacuum.Slice
open Torus.Vacuum.Slice.Continuation Torus.Vacuum.Comparison
open Torus.Vacuum.Slice.Continuation.Combined.Axial
open Torus.Vacuum.Slice.Continuation.Combined.Axial.RegularCover
open ScoreRows.Propagation ScoreRows.Propagation.Assembly.Smoothing.MatrixData
open YMCS.Curvature.Block YMCS.Curvature.Block.Matching
open YMCS.AnalyticHistory.Powers
open YMCS.Ward.Path YMCS.HighForm.Series
variable {l : ℕ+} {τ : ℝ} {p : Setup l τ 1}
open Cluster PairStep PairStep.Inherited
variable {r : Rule p} {X : Locations 2} {z ρ : ℝ} {initial : Frame r X z → Prop}
  {P : Controls} {s : Sample} {h : History 1 P z s}
variable {M N : Shape}
open Torus.WilsonLoop.Marked.Ball.Slot.PairSum (parent_gap)
local notation "siteGap" => Torus.WilsonLoop.Marked.Ball.Slot.PairSum.gap
namespace Transport
variable {F G : Frame r X z} {n : ℕ}
open YMCS.Descent.First Real
variable {q : Setup l τ 0} {C μ D : ℝ}

def Priced (q : Setup l τ 0) (C : ℝ) : Prop :=
  ∀ {M N : Shape} {n : ℕ} {o : Site N → Site M} {a : Row M →ₗ[ℝ] Row N},
    Pure.Follows l τ n o a → ∀ f : Face N,
    Pure.fee q (o (feet f)) (Pure.readCurl a f) ≤ C / ((l.val:ℝ)^2)^n

theorem large_block (ht : 0 < τ) :
    ∃ L : ℝ, ∀ l : ℕ+, Odd l.val → 32 ≤ l.val → L < l.val →
    ∃ (q : Setup l τ 0) (C : ℝ), 0 < C ∧ Priced q C := by
  obtain ⟨L,g⟩ := Pure.curl_prices ht
  refine ⟨L,fun l o h e => ?_⟩
  obtain ⟨q,c,b,_,d⟩ := g l o h e
  exact ⟨q,c,b,fun a f => (d a f 0).1⟩

def Fades (A : Fields M) (y : Site M) (μ D : ℝ) :=
  ∀ i, |links A i| ≤ D * exp (-μ * siteGap (AnalyticHistory.tail i) y)

lemma shifted {A : Fields M} {y : Site M} (u : Fades A y μ D)
    (m : 0 ≤ μ) (k : μ ≤ q.s₂.r) (d : 0 ≤ D) (x : Site M) (i : AngleSlot M) :
    |links A i| ≤ pointCost q x (AnalyticHistory.tail i) * (D * exp (-μ * siteGap x y)) := by
  refine (u i).trans ?_
  rw [pointCost,mul_left_comm,← Real.exp_add]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) d
  have p := mul_le_mul_of_nonneg_left
    (dist_triangle (locate x) (locate (AnalyticHistory.tail i)) (locate y)) m
  have b := mul_le_mul_of_nonneg_right k
    (dist_nonneg (x:=locate x) (y:=locate (AnalyticHistory.tail i)))
  unfold WilsonLoop.Marked.Ball.Slot.PairSum.gap
  linarith only [p,b]

lemma price_apply (a : Row M →ₗ[ℝ] ℝ) (x : Site M) {v : Row M} {b : ℝ}
    (h : ∀ i, |v i| ≤ pointCost q x (AnalyticHistory.tail i) * b) :
    |a v| ≤ Pure.fee q x a * b := by
  have e : ∑ i : AngleSlot M, v i • Pure.unitSlot i = v := by
    ext i
    simp [Pure.unitSlot,Pi.single_apply,Finset.sum_apply,mul_ite]
  rw [← e,map_sum,Pure.fee,sum_mul]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum (fun i _ => ?_))
  rw [map_smul,smul_eq_mul,abs_mul,mul_comm,mul_assoc]
  exact mul_le_mul_of_nonneg_left (h i) (abs_nonneg _)

def Localized (l : ℕ+) (n : ℕ) (T : Fields M → Fields N) (o : Site N → Site M)
    (σ C : ℝ) : Prop :=
  ∀ (A : Fields M) (y : Site M) (μ D : ℝ), 0 ≤ μ → μ ≤ σ → 0 ≤ D → Fades A y μ D →
    ∀ f : Face N, |diff (links (T A)) f| ≤
      C / ((l.val:ℝ)^2)^n * (D * exp (-μ * siteGap (o (feet f)) y))

theorem Reaches.decay {T : Fields M → Fields N} (e : Reaches l τ n T) (a : Priced q C) :
    ∃ o, Localized l n T o q.s₂.r C ∧
      ∀ x y, (siteGap x y + 12) / (l.val:ℝ)^n ≤ siteGap (o x) (o y) + 12 := by
  obtain ⟨o,P₀,k,t,d⟩ := e
  refine ⟨o,?_,d⟩
  intro A y μ D m b g z f
  rw [t]
  exact (price_apply (Pure.readCurl P₀ f) _ (shifted z m b g (o (feet f)))).trans
    (mul_le_mul_of_nonneg_right (a k f) (by positivity))

#print axioms large_block
#print axioms shifted
#print axioms price_apply
#print axioms Reaches.decay
end Transport
end YMCS.Marked.XJ.Match.Compatible.Carry
end
