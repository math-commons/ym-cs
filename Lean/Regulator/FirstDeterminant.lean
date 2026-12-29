import FirstScale

open Matrix Filter Topology Finset
open scoped ContDiff ComplexConjugate Classical
namespace YMCS.Torus.Vacuum.Slice
open Cells Schur.Estimate LatticePaths Prediction Germ Stationary
noncomputable section
variable {l : ℕ+} {M : Shape}

open YMCS.Ward.Path YMCS.HighForm.Series
open YMCS.AbsoluteSeries YMCS.AbsoluteComposition YMCS.Evaluation YMCS.MeanSeries
open YMCS.SpatialCost YMCS.RowSubstitution WilsonFree

variable {F : Space2 l M → ℝ} (W : Form F)
variable {m H : ℝ} (s : Scale l m H) {U : Field (fine l M)}
    (b : Controls m H W) (a : Reach (anchor l M) W.op 26) (c : Small s.η U)

def shifted (W : Form F) (U : Field (fine l M)) (t : ℝ) (u : Slot l M → ℝ) :=
  displace l M U (offset W t (wave u)).ofLp

def sourceBound (s : Scale l m H) (k : ℤ) :=
  (k.natAbs:ℝ) * 8 * size s.r s.K s.ρ * gain l m H s.α

def BoundAt {l : ℕ+} {M : Shape} (s : Scale l m H) (x : Site (fine l M))
    (L : HighSeries l M) (C : ℝ) :=
  cost (w (markAt l M) s.disk.data.pos.le {locate x}) L ≤ C

structure Relative (W : Form F) (s : Scale l m H)
    (U : Field (fine l M)) (k : ℤ) (z : ℝ) (L : Site (fine l M) → HighSeries l M) : Prop where
  bound : ∀ x, BoundAt s x (L x) (sourceBound s k * z)
  exact_value : ∀ (u : Slot l M → ℝ) (h : ∀ j, |u j| ≤ 1),
    determinant k U ≠ 0 ∧ determinant k (shifted W U (s.σ*z) u) ≠ 0 ∧
      Complex.exp (∑ x, evaluate (unitPoint u h) (L x)) =
        determinant k (shifted W U (s.σ*z) u) / determinant k U

include b a c in
theorem high_ratio (k : ℤ) {z : ℝ} (hp : 0 ≤ z) (hs : z ≤ s.limit) :
    ∃ L, Relative W s U k z L := by
  have h := fixed_fits s.window c (markAt l M) s.disk.data.pos.le
  obtain ⟨V,d⟩ := pivot_exists s.recipe s.disk h
  refine ⟨allocation s.recipe k (constantInput _ s.σ U) V (highInput W z),?_,?_⟩
  · intro x
    have t := allocated_cost d k (mul_nonneg (gain_pos s.decay l).le hp) (s.scaled hs)
      (high_fits W s.decay b a s.disk.data.pos.le hp s.rate) x
    rw [BoundAt,sourceBound,mul_assoc _ (gain _ _ _ _)]
    exact t
  · intro u hu
    have hY := (s.high_bound W b a hp hs).expand (by norm_num : (1/2:ℝ) ≤ 1)
    have t := allocated_value d k hY (unit_real u hu)
      (fixed_reads s.window c _) (s.reads_high W b a hp hs u hu)
    rw [fixed_still s.window c,moving_eq W s.window c] at t
    exact t

/-- Actual product cut for the full retained determinant. The
background domain of the center is selected after the shape. -/
theorem first_determinant (l : ℕ+) (hl : 2 ≤ l.val) {τ : ℝ} (ht : 0 < τ) :
    ∃ m H, ∃ s : Scale l m H, 0 < s.radius ∧
    ∀ (M : Shape) (β : ℝ), 0 < β →
      ∃ B : Branch l M β τ (fun Z => β*energy Z), ∃ q, 0 < q ∧ Inside B m H s.η q ∧
      ∀ V, Small q V →
        ∃ W : Form (bare l M τ (normalizedAction β (fun Z => β*energy Z)) V (B.center V)),
          Controls m H W ∧ ∀ k, ∀ z, 0 ≤ z → z ≤ s.limit →
          ∃ L, Relative W s (B.center V) k z L := by
  obtain ⟨_,_,_,_,_,m,H,_,p,h,w⟩ := stationary_wilson l hl ht
  obtain ⟨s⟩ := choose_scale l p h
  refine ⟨m,H,s,s.radius_pos,?_⟩
  intro M β hb
  obtain ⟨B,_,_,⟨r,e,b⟩,_⟩ := w (.start (fine l M) hb)
  obtain ⟨q,j,f⟩ := narrow B b.1 e s.window.e
  refine ⟨B,q,j,f,?_⟩
  intro V hV
  obtain ⟨W,t⟩ := (f.1.2.2.1 _ hV).2
  have g := small_mono (f.2 _ hV) (half_lt_self s.window.e).le
  exact ⟨W,t,fun k _ lo hi => high_ratio W s t (initial_range hb W) g k lo hi⟩


end
end YMCS.Torus.Vacuum.Slice
