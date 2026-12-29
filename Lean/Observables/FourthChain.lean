import FourthInteger

/-!
# Finite four-thirds paths with a verified endpoint rate
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical
namespace YMCS.Five.Exterior.Slab.Fourth
open Torus Torus.ShortTrace LimitRank Torus.ObservationGrid
variable {F : Box} {x y z t s K L R ε δ α μ : ℝ} {n : ℕ}
variable {P : Period → ℝ} {k : ℤ} {g : ℝ} {X : ℕ → ℝ} {f : ℝ → ℝ}
open YMCS.Marked InfiniteBox
variable {l d : ℕ} {S : ℝ}
variable {a b c e u₀ v₀ : ℝ}

def route (M : ℕ) : ℕ → List ℕ → Bool
  | a, [] => decide (0 < a ∧ 14*a ≤ M)
  | a, b::xs => chain M a b && route M b xs

def lastBound : ℕ → List ℕ → ℕ
  | a, [] => a
  | _, b::xs => lastBound b xs

structure Path (x : ℝ) (n : ℕ) (y : ℝ) : Prop where
  pos : 0 < y
  small : y ≤ 1/14
  run : ∀ {F : Box} {t : ℝ}, Trace F → 0 < t → defect F t ≤ x →
    defect F ((4/3)^n*t) ≤ y

lemma Path.prepend (s : Step x y) (a : Path y n z) : Path x (n+1) z := by
  refine ⟨a.pos,a.small,fun {F t} h p e => ?_⟩
  rw [pow_succ,mul_assoc,show 4/3*t = 4*t/3 by ring]
  exact a.run h (by positivity) (s.bound h p e)

theorem from_route {M a : ℕ} {xs : List ℕ} (p : 0 < M) (h : route M a xs = true) :
    Path ((a:ℝ)/M) xs.length ((lastBound a xs:ℝ)/M) := by
  induction xs generalizing a with
  | nil =>
    obtain ⟨b,c⟩ := of_decide_eq_true h
    simp only [lastBound,List.length_nil]
    refine ⟨by positivity,?_,?_⟩
    · rw [div_le_div_iff₀ (by positivity) (by norm_num),one_mul,mul_comm]
      exact_mod_cast c
    intro F t _ _ e
    simpa using e
  | cons i xs ih =>
    obtain ⟨b,c⟩ := Bool.and_eq_true_iff.mp h
    exact Path.prepend (chain_step p b) (ih c)

def rate (R : ℝ) (n : ℕ) (y : ℝ) := squareRate ((4/3)^n*R) y

theorem Path.start (w : Path x n y) (h : Trace F) (p : 0 < R) (e : defect F R ≤ x) :
    SquareAt F ((4/3)^n*R) (rate R n y) := by
  have q : 0 < (4/3:ℝ)^n*R := by positivity
  have j := w.run h p e
  have b := w.pos
  refine ⟨q,square_rate_pos q w.pos w.small,j.trans w.small,j.trans ?_⟩
  rw [rate,squareRate,neg_mul,div_mul_cancel₀ _ q.ne',exp_neg,exp_log (by positivity),inv_div]
  exact le_of_eq (by ring)

lemma Path.weaken (w : Path x n y) (e : z ≤ x) : Path z n y :=
  ⟨w.pos,w.small,fun h p d => w.run h p (d.trans e)⟩

lemma via_route {M a b : ℕ} {xs : List ℕ} (p : 0 < M) (h : route M a xs = true)
    (v : xs.length = n) (j : lastBound a xs = b) (e : x ≤ (a:ℝ)/M)
    (i : (b:ℝ)/M = y) : Path x n y := by
  rw [← v,← i,← j]
  exact Path.weaken (from_route p h) e

#print axioms Path.prepend
#print axioms from_route
#print axioms Path.start
#print axioms Path.weaken
#print axioms via_route

end YMCS.Five.Exterior.Slab.Fourth
