import PathMeasures
open Matrix Filter Finset Topology
open scoped Classical ComplexConjugate
namespace YMCS.Torus.Vacuum.Slice.ScoreRows.Propagation.Assembly.Moving.Retained.Path
noncomputable section
open Cells YMCS.Ward.Path YMCS.Ward YMCS.AnalyticHistory
open YMCS.AbsoluteSeries YMCS.SpatialCost YMCS.RowSubstitution
open YMCS.AbsoluteComposition YMCS.MeanSeries YMCS.Evaluation
open YMCS.KernelRows YMCS.Torus.WilsonFree
variable {l : ℕ+} {M : Shape} {r t d K C : ℝ} (h : 0 < r)
open scoped Matrix.Norms.L2Operator
open YMCS.SpectralRows
variable {θ s : ℝ} {F : Kernel (fine l M)}

open WilsonFree.Layers
variable {X Y : Mat l M} {G : Kernel (fine l M)}

variable (p : 0 ≤ t) (a : BoundAt h t K X F) (b : BoundAt h t C Y G)


include p a in
lemma BoundAt.weaken (w : K ≤ C) : BoundAt h t C X F :=
  ⟨a.nn.trans w,KernelRows.mono a.whole w,KernelRows.mono a.flat w,
    KernelRows.mono a.change (mul_le_mul_of_nonneg_right w p)⟩

include a b in
lemma BoundAt.plus : BoundAt h t (K+C) (X+Y) (F+G) := by
  refine ⟨add_nonneg a.nn b.nn,KernelRows.pair a.whole b.whole,
    by rw [model_add]; exact KernelRows.pair a.flat b.flat,?_⟩
  rw [model_add,add_sub_add_comm,add_mul]
  exact KernelRows.pair a.change b.change

include a b in
lemma BoundAt.minus : BoundAt h t (K+C) (X-Y) (F-G) := by
  refine ⟨add_nonneg a.nn b.nn,rows_diff h a.whole b.whole,
    by rw [model_sub]; exact rows_diff h a.flat b.flat,?_⟩
  rw [model_sub,sub_sub_sub_comm,add_mul]
  exact rows_diff h a.change b.change

include p a b in
lemma BoundAt.times : BoundAt h t (2*K*C) (X*Y) (F*G) := by
  have y := mul_nonneg a.nn b.nn
  have w : K*C ≤ 2*K*C := by linarith only [y]
  refine ⟨y.trans w,KernelRows.mono (KernelRows.product a.whole b.whole b.nn) w,?_,?_⟩
  · rw [model_mul]
    exact KernelRows.mono (KernelRows.product a.flat b.flat b.nn) w
  rw [model_mul,show X*Y-model M F*model M G =
    (X-model M F)*Y + model M F*(Y-model M G) by rw [sub_mul,mul_sub]; abel,
    show 2*K*C*t = K*t*C + K*(C*t) by ring]
  exact KernelRows.pair (KernelRows.product a.change b.whole b.nn)
    (KernelRows.product a.flat b.change (mul_nonneg b.nn p))

include p a in
lemma BoundAt.scale {u : ℝ} (w : u ∈ Set.Icc (0:ℝ) 1) :
    BoundAt h t K (u • X) (u • F) := by
  have q : |u| ≤ 1 := (abs_of_nonneg w.1).le.trans w.2
  have z := mul_le_of_le_one_left a.nn q
  refine ⟨a.nn,KernelRows.mono (KernelRows.scale a.whole u) z,?_,?_⟩
  · rw [model_scale]
    exact KernelRows.mono (KernelRows.scale a.flat u) z
  rw [model_scale,← smul_sub]
  exact KernelRows.mono (KernelRows.scale a.change u) (mul_le_of_le_one_left
    (mul_nonneg a.nn p) q)
end
end YMCS.Torus.Vacuum.Slice.ScoreRows.Propagation.Assembly.Moving.Retained.Path
