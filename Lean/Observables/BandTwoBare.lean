import BandTwoGap
import BandIff

/-!
# A characterization on paired bare partition functions, two shapes per scale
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

structure TwoBare (g : ℝ) (k : ℤ) (d : ℕ) (S R : ℝ) (b₀ : ℕ → ℝ) : Prop where
  pos : 0 < R
  rank : 2 ≤ d
  start : ∃ᶠ o in atShape S R (2*R) (2*R), rawCost g k d o ≤ 1/16
  nn : ∀ n, 0 ≤ b₀ n
  small : ∀ n, b₀ n ≤ 1/1024
  limit : Tendsto b₀ atTop (𝓝 0)
  floor : ∀ n, let t := side R n
    Floor g k d S (2*t) t (2*t) (b₀ n) ∧ Floor g k d S (2*t) (2*(2*t)) t (b₀ n)

lemma TwoBare.chain (p : 0 < g) (a : Candidate g k P) (s : 0 < S)
    (w : TwoBare g k d S R b₀) : TwoChain (Stress.rect P) d R b₀ := by
  have h := w.pos
  refine ⟨h,w.rank,le_of_tendsto_of_frequently (limit_cost p a s h
    (by positivity) (by positivity) d) w.start,w.nn,fun n =>
      by linarith only [w.small n],w.limit,?_⟩
  intro n
  obtain ⟨v,z⟩ := w.floor n
  have i := side_pos h n
  have j : 0 < 2*side R n := by positivity
  exact ⟨ge_of_tendsto_of_frequently (limit_cost p a s j i j d) v,
    ge_of_tendsto_of_frequently (limit_cost p a s j (by positivity) i d) z⟩

theorem TwoBare.clovers (s : 0 < S) (w : TwoBare 1 l d S R b₀) : ∃ α, Ranked l d α := by
  obtain ⟨P,a,_⟩ := Descent.common_profile (l:ℤ) one_pos
  exact (w.chain one_pos a s).clovers a

theorem two_iff (p : 0 < g) (a : Candidate g k P) (s : 0 < S) (r : 2 ≤ d) :
    (∃ R b₀, TwoBare g k d S R b₀) ↔
      ∃ R z, 0 < R ∧ Uniform (box P R) z (log d) := by
  constructor
  · rintro ⟨R,b,u⟩
    obtain ⟨L,x,v⟩ := (u.chain p a s).chain (raw_trace p a)
    have q := v.stable p a 0
    rwa [show slide P 0 = P by funext x; simp [slide]] at q
  intro h
  obtain ⟨R,b,w⟩ := (test_iff p a s (show 0 < d by omega)).mpr h
  exact ⟨R,b,w.pos,r,w.start.mono (fun _ k => k.trans (by norm_num [cap])),
    w.nn,fun n => (w.small n).trans (by norm_num [cap]),w.limit,fun n => (w.floor n).2⟩

#print axioms TwoBare.chain
#print axioms TwoBare.clovers
#print axioms two_iff

end YMCS.Five.Exterior.Slab.Band
