import BandGap

/-!
# A test involving only pairs of bare partition functions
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

def rawCost (g : ℝ) (k : ℤ) (d : ℕ) (o : Mesh S) :=
  (-log (rawMoment g k o 2) - log d)*d

abbrev atShape (S t x y : ℝ) :=
  approach (thermalNode (R:=S)) (cell t x y)

lemma limit_cost (p : 0 < g) (a : Candidate g k P) (s : 0 < S)
    (h : 0 < t) (i : 0 < x) (j : 0 < y) (d : ℕ) :
    Tendsto (rawCost g k d) (atShape S t x y) (𝓝 (cost (Stress.rect P) d t x y)) := by
  have q := raw_moment_limit (u:=(x/t,y/t)) (m:=2) p a h s (div_pos i h)
    (div_pos j h) (by decide)
  have v := (((q.log (exp_pos _).ne').neg).sub_const (log d)).mul_const (d:ℝ)
  simp only [probMoment,logPower,log_exp,shapeFilter,box,Nat.cast_ofNat,div_mul_cancel₀ _ h.ne',
    one_mul,neg_sub] at v
  exact v

def Begin (g : ℝ) (k : ℤ) (d : ℕ) (S R : ℝ) :=
  ∃ᶠ o in atShape S R (2*R) (2*R), rawCost g k d o ≤ cap

def Floor (g : ℝ) (k : ℤ) (d : ℕ) (S t x y b : ℝ) :=
  ∃ᶠ o in atShape S t x y, -b ≤ rawCost g k d o

def Floors (g : ℝ) (k : ℤ) (d : ℕ) (S t b : ℝ) :=
  Floor g k d S (2*t) t t b ∧ Floor g k d S (2*t) t (2*t) b ∧
    Floor g k d S (2*t) (2*(2*t)) t b

structure Test (g : ℝ) (k : ℤ) (d : ℕ) (S R : ℝ) (b₀ : ℕ → ℝ) : Prop where
  pos : 0 < R
  rank : 0 < d
  start : Begin g k d S R
  nn : ∀ n, 0 ≤ b₀ n
  small : ∀ n, b₀ n ≤ cap
  limit : Tendsto b₀ atTop (𝓝 0)
  floor : ∀ n, Floors g k d S (side R n) (b₀ n)

theorem Test.chain (p : 0 < g) (a : Candidate g k P) (s : 0 < S)
    (w : Test g k d S R b₀) : Chain (Stress.rect P) d R b₀ := by
  have h := w.pos
  refine ⟨h,w.rank,le_of_tendsto_of_frequently (limit_cost p a s h
    (by positivity) (by positivity) d) w.start,w.nn,w.small,w.limit,?_⟩
  intro n
  obtain ⟨u,v,z⟩ := w.floor n
  have i := side_pos h n
  have j : 0 < 2*side R n := by positivity
  exact ⟨ge_of_tendsto_of_frequently (limit_cost p a s j i i d) u,
    ge_of_tendsto_of_frequently (limit_cost p a s j i j d) v,
    ge_of_tendsto_of_frequently (limit_cost p a s j (by positivity) i d) z⟩

theorem Test.clovers (s : 0 < S) (w : Test 1 l d S R b₀) : ∃ α, Ranked l d α := by
  obtain ⟨P,a,_⟩ := Descent.common_profile (l:ℤ) one_pos
  exact (w.chain one_pos a s).clovers a

#print axioms limit_cost
#print axioms Test.chain
#print axioms Test.clovers

end YMCS.Five.Exterior.Slab.Band
