import WOffsetMargins
import WilsonSpaceTorusMesh
/-! Continuum margins provide a linear number of mesh layers on a common subsequence. -/
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Filter Finset
open scoped Classical Topology ComplexConjugate ComplexOrder
namespace YMCS.Torus.WilsonLoop.Time.Separation
open LatticePaths Vacuum Bridge YMCS.Marked.FiniteLevel.FiveBox SiteCut YMCS.Marked
open Marked.Ball.Selection Marked.Ball.Slot.PairSum
open Profile
variable {N : Shape} {β : ℝ} {k r n a b : ℕ}

open Profile.Quadrature.Reconstruction
open scoped InnerProductSpace
variable {M : ℕ → Shape} {b₀ : ℕ → ℝ} {θ α γ s t : ℝ}
    {X Y : ℕ → ℕ} {u d f : ℕ → ℤ} {v w : ∀ i, Plane.Base (M i)}

structure Setting (M : ℕ → Shape) (b₀ : ℕ → ℝ) (k : ℕ) (X Y : ℕ → ℕ) (θ α γ : ℝ) : Prop where
  cube : ∀ i, Cubic (M i)
  A : OpenData M b₀ k (fun i => boxSquare _ (X i)) θ atTop
  B : OpenData M b₀ k (fun i => boxSquare _ (Y i)) θ atTop
  subcritical : θ < 1
  left : Tendsto (fun i => (X i:ℝ) / span M i) atTop (𝓝 α)
  right : Tendsto (fun i => (Y i:ℝ) / span M i) atTop (𝓝 γ)
  a : α ∈ Set.Ico (0:ℝ) (1/2)
  b : γ ∈ Set.Ico (0:ℝ) (1/2)

variable (D : Setting M b₀ k X Y θ α γ)
include D

lemma Setting.pull {j : ℕ → ℕ} (h : Tendsto j atTop atTop) :
    Setting (M ∘ j) (b₀ ∘ j) k (X ∘ j) (Y ∘ j) θ α γ :=
  ⟨fun i => D.cube (j i),D.A.pull h,D.B.pull h,D.subcritical,
    D.left.comp h,D.right.comp h,D.a,D.b⟩

theorem Setting.supports (P : StripFrame) (x : s ∈ Set.Ioo γ (1-α)) (y : t ∈ Set.Ioo (0:ℝ) 1)
    (l : Near (span M) atTop d s) (h : Near (span M) atTop u t) :
    ∃ (c : ℝ) (R : ℕ → ℤ), 0 < c ∧ ∀ᶠ i in atTop,
      c * span M i ≤ (R i:ℝ) ∧ TimeRoom (M i) (R i) (u i) ∧
      StripFrame.Room P (M i) (X i) (Y i) (R i) (d i) := by
  let c := margin α γ s t / 8
  have p : 0 < c := div_pos (margin_pos D.a.2 D.b.2 x.1 x.2 y) (by norm_num)
  let R := slotAt (span M) (2*c)
  have q : Tendsto (fun i => (R i:ℝ) / span M i) atTop (𝓝 (2*c)) :=
    D.A.prices.samples (2*c)
  have z : Tendsto (fun i => (4:ℝ) / span M i) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ((tendsto_natCast_atTop_atTop (R:=ℝ)).comp D.A.prices.grows)
  unfold Near at l h
  have g : Tendsto (fun i => margin ((X i:ℝ) / span M i) ((Y i:ℝ) / span M i)
      ((d i:ℝ) / span M i) ((u i:ℝ) / span M i)) atTop (𝓝 (margin α γ s t)) :=
    (h.min (tendsto_const_nhds.sub h)).min
      (((tendsto_const_nhds.sub D.left).min (tendsto_const_nhds.sub D.right)).min
        ((l.sub D.right).min ((tendsto_const_nhds.sub D.left).sub l)))
  have step : 2*(2*c)+0 < margin α γ s t := by unfold c at *;linarith only [p]
  refine ⟨c,R,p,?_⟩
  filter_upwards [D.A.legal,q.eventually (lt_mem_nhds (show c < 2*c by linarith)),
    Filter.Tendsto.eventually_lt ((q.const_mul 2).add z) g step] with i e w r
  have b : (0:ℝ) < span M i := by exact_mod_cast (M i 2).pos
  have m := (lt_div_iff₀ b).mp w
  have a : 0 ≤ R i := by exact_mod_cast (mul_pos p b).le.trans m.le
  refine ⟨m.le,margin_rooms P (D.cube i) e.1 a ?_⟩
  rw [add_div,mul_div_assoc]
  exact r.le

#print axioms Setting.supports

end YMCS.Torus.WilsonLoop.Time.Separation
