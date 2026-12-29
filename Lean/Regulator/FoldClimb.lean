import FoldIncrements
set_option autoImplicit false
open Matrix Filter Topology Finset
open scoped ContDiff ComplexConjugate Classical Matrix.Norms.L2Operator
namespace YMCS.Torus.Vacuum.Forest.Fold
open Slice Comparison YMCS.LatticePaths YMCS.Torus.Vacuum.Germ Prediction
open ScoreRows.Propagation.Assembly.Moving
open YMCS.Ward YMCS.Ward.Path YMCS.Ward.Link
open YMCS.AbsoluteComposition YMCS.AbsoluteSeries YMCS.SpatialCost
open YMCS.Degrees YMCS.SeriesGradient
open Slice.Continuation
noncomputable section
variable {M : Shape} {K R : ℕ} {U V : Field M} {δ r ε t b ρ L : ℝ}
variable {x y : Site M} {g : Frames M} {μ C : ℝ}

lemma climb (q : 0 < r) (h : Small r U) (e : 0 ≤ ε) (a : near U x (6*K+2) ε)
    (u : (6*K:ℕ)*ε ≤ r) {n m : Pair} (b : bounded K m) (j : ℕ)
    (d : n ≤ m) (t : stepsOf m ≤ stepsOf n + j) :
    op.d (walk U x n) (walk U x m) ≤ (j:ℝ)*2*r := by
  induction j generalizing n with
  | zero =>
    have g : n = m := by
      by_contra z
      obtain ⟨i,k,y⟩ := rise_pair d z
      have := steps_mono y
      rw [plus_steps] at this
      omega
    rw [g,op.zero]
    simp
  | succ j ih =>
    by_cases z : n = m
    · rw [z,op.zero]; positivity
    obtain ⟨i,k,y⟩ := rise_pair d z
    have g := ih y (by rw [plus_steps]; omega)
    have t₁ : bounded K n :=
      ⟨fun z => (d.1 z).trans (b.1 z),fun z => (d.2 z).trans (b.2 z)⟩
    have s := walk_increment i k t₁ e a h
    refine (op.triangle _ (walk U x (more n i k)) _).trans ?_
    push_cast
    linarith only [u,s,g]

lemma between (q : 0 < r) (h : Small r U) (e : 0 ≤ ε) (a : near U x (6*K+2) ε)
    (u : (6*K:ℕ)*ε ≤ r) {j : ℕ} (z : j < K) (y : Site M) :
    op.d (center U x j y) (center U x (j+1) y) < 24*r := by
  have d := changing_radius x y j
  have b : bounded K (dirs x (j+1) y) := by
    have t := bound x y (j+1)
    exact ⟨fun i => (t.1 i).trans z,fun i => (t.2 i).trans z⟩
  by_cases g : dirs x j y = dirs x (j+1) y
  · unfold center; rw [g,op.zero]; positivity
  obtain ⟨i,k,m⟩ := rise_pair d.1 g
  have f := climb q h e a u b 11 m (by rw [plus_steps]; have := d.2; omega)
  have t₁ : bounded K (dirs x j y) := by
    have t := bound x y j
    exact ⟨fun i => (t.1 i).trans z.le,fun i => (t.2 i).trans z.le⟩
  have s := walk_increment i k t₁ e a h
  refine (op.triangle _ (walk U x (more (dirs x j y) i k)) _).trans_lt ?_
  unfold center
  norm_num at f
  linarith only [s,f,u]

lemma frame_zero (U : Field M) (x : Site M) : center U x 0 = 1 := by
  funext y
  simp [center,walk,word,dirs,back,front,row,axis,Links.along]

end
end YMCS.Torus.Vacuum.Forest.Fold
