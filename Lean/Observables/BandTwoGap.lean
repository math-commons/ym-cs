import BandTwoEdges

/-!
# The two shape test implies the prescribed thermal rank and the common clover gap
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

lemma TwoChain.extend (a : Trace F) (u : TwoChain F d R b₀) :
    ∃ b : ℕ → ℝ, Tendsto b atTop (𝓝 0) ∧ ∀ n, 0 ≤ b n ∧ Guards F d (side R (n+1)) (b n) := by
  let f := fun n => extra d (mainCost F d (side R n)) (nextCost F d (side R n))
  have k : 0 < d := by have := u.rank;omega
  obtain ⟨x,y⟩ := u.readings a
  have p : Tendsto f atTop (𝓝 0) := extra_zero k x y
  refine ⟨fun n => |f n| + b₀ (n+1),?_,?_⟩
  · have v := p.abs.add (u.limit.comp (tendsto_add_atTop_nat 1))
    rw [abs_zero,add_zero] at v
    exact v
  intro n
  have h := side_pos u.pos n
  have i : 0 < 2*side R n := by positivity
  have g : f n ≤ cost F d (2*(2*side R n)) (2*side R n) (2*side R n) :=
    extension a k h i i
  have w := u.guard (n+1)
  have z := u.nn (n+1)
  refine ⟨add_nonneg (abs_nonneg _) z,?_,?_,?_⟩
  · rw [side_succ]
    linarith only [g,z,neg_le_abs (f n)]
  · linarith only [w.first,abs_nonneg (f n)]
  linarith only [w.second,abs_nonneg (f n)]

theorem TwoChain.chain (a : Trace F) (u : TwoChain F d R b₀) :
    ∃ L b, Chain F d L b := by
  obtain ⟨b,l,h⟩ := u.extend a
  have p : 0 < cap := by norm_num [cap]
  obtain ⟨N,v⟩ := eventually_atTop.mp ((l.eventually (gt_mem_nhds p)).and
    ((tendsto_add_atTop_nat 1).eventually (u.shrink a p)))
  have z (n : ℕ) : side (side R (N+1)) n = side R (n+N+1) := by
    rw [Nat.add_assoc,side,side,side,pow_add (2:ℝ) n (N+1),mul_assoc]
  refine ⟨_,fun n => b (n+N),side_pos u.pos (N+1),by have := u.rank;omega,
    (le_max_left _ _).trans (v _ le_rfl).2,fun n => (h _).1,fun n =>
      (v _ (Nat.le_add_left N n)).1.le,l.comp (tendsto_add_atTop_nat N),?_⟩
  intro n
  rw [z]
  exact (h _).2

theorem TwoChain.clovers (a : Candidate 1 l P) (u : TwoChain (Stress.rect P) d R b₀) :
    ∃ α, Ranked l d α := by
  obtain ⟨L,b,v⟩ := u.chain (raw_trace one_pos a)
  exact v.clovers a

#print axioms TwoChain.extend
#print axioms TwoChain.chain
#print axioms TwoChain.clovers

end YMCS.Five.Exterior.Slab.Band
