import JointSquares

/-!
# A one-sided signed test confined to squares in space
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical
namespace YMCS.Five.Exterior.Slab.Band
open Torus Torus.ShortTrace LimitRank Torus.ObservationGrid
variable {F : Box} {x y z t s K L R ε δ α μ : ℝ} {n : ℕ}
variable {P : Period → ℝ} {k : ℤ} {g : ℝ} {X : ℕ → ℝ} {f : ℝ → ℝ}
open YMCS.Marked InfiniteBox
variable {l : ℕ} {S : ℝ}
variable {d : ℕ}
variable {W : ℕ → ℝ} {B C D e b : ℝ}
variable {b₀ : ℕ → ℝ}
open Strip.Cutoff Integrated
variable {β w : ℕ → ℝ}
variable {u : ℝ}
variable {H J τ : ℝ} {A M U V : ℕ → ℝ}

structure SquareBare (g : ℝ) (k : ℤ) (d : ℕ) (S R : ℝ) (b₀ : ℕ → ℝ) : Prop where
  pos : 0 < R
  rank : 2 ≤ d
  start : ∃ᶠ o in atShape S R (2*R) (2*R), rawCost g k d o ≤ 1/32
  nn : ∀ n, 0 ≤ b₀ n
  small : ∀ n, b₀ n ≤ 1/512
  limit : Tendsto b₀ atTop (𝓝 0)
  floor : ∀ n, let t := side R n
    ∃ᶠ o in atShape S t t t, -b₀ n ≤ squareSample g k d o

lemma SquareBare.chain (p : 0 < g) (a : Candidate g k P) (s : 0 < S)
    (w : SquareBare g k d S R b₀) : JointChain (Stress.rect P) d R b₀ := by
  have h := w.pos
  refine ⟨h,w.rank,le_of_tendsto_of_frequently (limit_cost p a s h
    (by positivity) (by positivity) d) w.start,w.nn,fun n =>
      by linarith only [w.small n],w.limit,?_⟩
  intro n
  exact (ge_of_tendsto_of_frequently (square_sample_limit p a s (side_pos h n) d)
    (w.floor n)).trans (square_guard (raw_trace p a) (side_pos h n) d)

theorem SquareBare.clovers (s : 0 < S) (w : SquareBare 1 l d S R b₀) : ∃ α, Ranked l d α := by
  obtain ⟨P,a,_⟩ := Descent.common_profile (l:ℤ) one_pos
  exact (w.chain one_pos a s).clovers a

lemma square_guard_tends (h : 0 < R) (v : Uniform (box P R) z (log d)) :
    Tendsto (squareGuard (Stress.rect P) d) atTop (𝓝 0) := by
  have i : (1:ℝ)/2 ≤ 1 := by norm_num
  have j : (1:ℝ)/2 ≤ 2 := by norm_num
  have k : (1:ℝ)/2 ≤ 2*2 := by norm_num
  have a := large_box v h i j j
  have b := large_box v h k i i
  have c := large_box v h i k k
  have q := (((((a.const_mul 9).sub b).sub (c.const_mul 2)).sub_const (6*log d)).mul_const
    (d:ℝ)).mul_const (2/3)
  rw [show (9*log d-log d-2*log d-6*log d)*(d:ℝ)*(2/3) = 0 by ring] at q
  refine q.congr fun L => ?_
  unfold squareGuard shifted box Stress.rect
  rw [one_mul, mul_assoc (2:ℝ) 2 L]
  ring

#print axioms SquareBare.chain
#print axioms SquareBare.clovers
#print axioms square_guard_tends

end YMCS.Five.Exterior.Slab.Band
