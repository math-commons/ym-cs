import ParityScalarSum
import ParityScalarSignal
/-!
# A pointwise estimate on three contraction labels suffices for the continuum comparison
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Torus.ParityClover.Grid
open Vacuum Vacuum.Slice Vacuum.Slice.Continuation Cells Vacuum.Comparison
open YMCS.Marked YMCS.Marked.XJ.Match YMCS.Marked.XJ.Match.Compatible
open Vacuum.Slice.Continuation.Combined.Axial
open Vacuum.Slice.Continuation.Combined.Axial.RegularCover
open Compatible.Carry
variable {l : ℕ+} {τ : ℝ} {g L : ℝ}

open YMCS.Curvature.Block.Matching Cluster
variable {S : LadderScheme l τ 1} {r : Rule S.setup} {hL : 0 < L}
    {P : Controls} {v : ℕ+} {u w b : ℕ}

open Aligned Vacuum.Slice.ScoreRows.Propagation.Assembly.Smoothing.MatrixData
variable {ht : 0 < τ} {hg : 0 < g} {ε : ℝ}
variable {n : ℕ}

open YMCS.CloverTail

/-- A candidate expansion of the omitted terms. The summed array vanishes off
    the specified four classes. B may depend on the fixed stopping grid. -/
def triangles (w b n k u : ℕ) (q A B R : ℝ) : Prop :=
  let S := range (w+u+1)
  ∃ W : ℕ → ℕ → ℕ → ℝ,
    R = ∑ a ∈ S, ∑ c ∈ S, ∑ e ∈ S, W a c e ∧
    (∀ a ∈ S, ∀ c ∈ S, ∀ e ∈ S, W a c e ≠ 0 → omitted w b n k a c e) ∧
    (∀ a ∈ S, ∀ c ∈ S, ∀ e ∈ S, max a (max c e) ≠ w+u →
      |W a c e| ≤ A * q^exponent w a c e) ∧
    (∀ a ∈ S, ∀ c ∈ S, ∀ e ∈ S, max a (max c e) = w+u →
      |W a c e| ≤ (B*q^u) * q^endExponent w u a c e)

theorem triangles.bound {q A B R : ℝ} {k : ℕ} (h : triangles w b n k u q A B R)
    (p : 0 ≤ q) (a : q < 1) (ha : 0 ≤ A) (hb : 0 ≤ B) :
    |R| ≤ (A * (q^b + q^n + q^k) + B*q^u) * (4 * mass q ^ 3) := by
  obtain ⟨W,rfl,s,d,t⟩ := h
  refine le_trans ?_ (scale_sum p a ha (mul_nonneg hb (pow_nonneg p _))
    w b n k u _ W s d t)
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
  exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => abs_sum_le_sum_abs _ _)

theorem triangle_limit {q : ℝ} (hq : 0 ≤ q) (y : q < 1) (A B : ℝ) (he : 0 < ε) :
    ∀ᶠ b : ℕ in atTop, ∀ᶠ n : ℕ in atTop, ∀ᶠ k : ℕ in atTop, ∀ᶠ u : ℕ in atTop,
      (A * (q^b + q^n + q^k) + B*q^u) * (4 * mass q ^ 3) ≤ ε := by
  have z := tendsto_pow_atTop_nhds_zero_of_lt_one hq y
  have t (C : ℝ) := ((z.const_mul C).mul_const (4 * mass q ^ 3))
  simp only [mul_zero,zero_mul] at t
  have s : (0:ℝ) < ε/4 := by positivity
  have v := (t A).eventually (ge_mem_nhds s)
  filter_upwards [v] with b db
  filter_upwards [v] with n dn
  filter_upwards [v] with k dk
  filter_upwards [(t B).eventually (ge_mem_nhds s)] with u du
  simp only [mul_add,add_mul]
  linarith only [db,dn,dk,du]

def triangleTest (S : LadderScheme l τ 1) (r : Rule S.setup) (hL : 0 < L)
    (g : ℝ) (ht : 0 < τ) (v : ℕ+) (P : Controls) :=
  ∃ q A B : ℝ, 0 ≤ q ∧ q < 1 ∧ 0 ≤ A ∧ 0 ≤ B ∧
    ∃ᶠ b in atTop, ∃ᶠ n in atTop, ∃ᶠ k in atTop,
      ∀ᶠ u in atTop, ∀ᶠ w in atTop,
        ∃ R ∈ omittedValues S r hL g ht v P b n k u w, triangles w b n k u q A B R

theorem triangleTest.small (h : triangleTest S r hL g ht v P) :
    gaussianTest S r hL g ht v P := by
  obtain ⟨q,A,B,p,a,y,z,c⟩ := h
  intro ε he
  refine (c.and_eventually (triangle_limit p a A B he)).mono fun b hb => ?_
  refine (hb.1.and_eventually hb.2).mono fun n hn => ?_
  refine (hn.1.and_eventually hn.2).mono fun k hk => ?_
  filter_upwards [hk.1,hk.2] with u x d
  filter_upwards [x] with w f
  obtain ⟨R,j,i⟩ := f
  exact ⟨R,j,(i.bound p a y z).trans d⟩

#print axioms triangles.bound
#print axioms triangle_limit
#print axioms triangleTest.small
end YMCS.Torus.ParityClover.Grid
end
