import SquareWidthPanel

/-!
# A single cut at each size suffices at any speed of convergence
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical
namespace YMCS.Five.Exterior.Slab.SquareSequence
open Torus Torus.ShortTrace LimitRank Torus.ObservationGrid
variable {F : Box} {x y z t s K L R ε δ α μ : ℝ} {n : ℕ}
variable {P : Period → ℝ} {k : ℤ} {g : ℝ} {X : ℕ → ℝ} {f : ℝ → ℝ}
open YMCS.Marked InfiniteBox
open Band
variable {l d : ℕ} {S : ℝ}
variable {B C D e b u v w : ℝ}
variable {Y A : ℕ → ℝ}
open Strip.Cutoff Integrated
variable {β prices : ℕ → ℝ}

def Often (β prices : ℕ → ℝ) (g : ℝ) (k : ℤ) (R : ℝ) (d : ℕ) :=
  ∀ δ : ℝ, 0 < δ → ∀ᶠ n in atTop, AtSquare β prices g k (scale R n/4) d δ

theorem Often.pins (a : Candidate g k P) (p : 0 < g) (r : Profile β prices g k P)
    (j : ∀ i, 0 < β i) (b : Tendsto β atTop (𝓝[>] 0)) (c : 0 < R)
    (u : 0 < d) (v : Often β prices g k R d) : Pins (Stress.rect P) d R := by
  have both (e : ℝ) (he : 0 < e) : ∀ᶠ n in atTop,
      |Band.cost (Stress.rect P) d (scale R n/4) (scale R n) (scale R n)| < e ∧
      |Band.cost (Stress.rect P) d (scale R n/2) (scale R n) (scale R n)| < e := by
    have h : Tendsto (fun δ : ℝ => δ) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    have g₁ : Tendsto (fun δ : ℝ => 4*d*δ) (𝓝[>] 0) (𝓝 0) := by
      simpa using h.const_mul (4*(d:ℝ))
    have g₂ : Tendsto (fun δ : ℝ => √(3*d*δ)) (𝓝[>] 0) (𝓝 0) := by
      simpa using (h.const_mul (3*(d:ℝ))).sqrt
    have g₃ : Tendsto (fun δ : ℝ => 64*d*√(3*d*δ)^2) (𝓝[>] 0) (𝓝 0) := by
      simpa using (g₂.pow 2).const_mul (64*(d:ℝ))
    have m : (0:ℝ)<1/2 := by norm_num
    have pos : ∀ᶠ δ in 𝓝[>] (0:ℝ), 0 < δ := self_mem_nhdsWithin
    obtain ⟨δ,k,i,f,t,s⟩ := (pos.and ((h.eventually (gt_mem_nhds m)).and
      ((g₁.eventually (gt_mem_nhds he)).and ((g₂.eventually (gt_mem_nhds m)).and
      (g₃.eventually (gt_mem_nhds he)))))).exists
    filter_upwards [v δ k] with n w
    have l := scale_pos c n
    have o : 0 < scale R n/4 := by positivity
    obtain ⟨x,y⟩ := w.costs a p r j b o u i.le (sqrt_nonneg _) t.le
      (le_of_eq (Real.sq_sqrt (by positivity)).symm)
    rw [show 4*(scale R n/4)=scale R n by ring] at x y
    rw [show 2*(scale R n/4)=scale R n/2 by ring] at y
    have z := count_anti (raw_trace p a) o l l (by linarith : scale R n/4 ≤ scale R n/2) d
    have low := (neg_lt_neg s).trans_le y
    have high := x.trans_lt f
    exact ⟨abs_lt.mpr ⟨low.trans_le z,high⟩,abs_lt.mpr ⟨low,z.trans_lt high⟩⟩
  refine ⟨c,u,Metric.tendsto_nhds.mpr ?_,Metric.tendsto_nhds.mpr ?_⟩
  · intro e h
    filter_upwards [both e h] with n w
    simpa only [Real.dist_eq,sub_zero] using w.1
  intro e h
  filter_upwards [both e h] with n w
  simpa only [Real.dist_eq,sub_zero] using w.2

#print axioms Often.pins

end YMCS.Five.Exterior.Slab.SquareSequence
