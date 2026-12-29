import CountsStep

/-!
# Widen a side of the signed regulator with any spectator length
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical
namespace YMCS.Five.Exterior.Counts
open Torus Torus.ShortTrace LimitRank Torus.ObservationGrid
open YMCS.Marked
open Slab.AlongTime
open Slab.AlongTime.Lattice (density_bounds)
open Stress (TwoStep leafLog bareList bare_valid unitWeight normalize_sum)
variable {β ε α B C L R η μ z M : ℝ} {k : ℤ} {l d : ℕ}
variable {n j m t s x y a b c i r h K : ℕ}
variable {X D Y : ℕ → ℝ} {P : Period → ℝ} {q : Mesh 1}
variable {G : ℕ → ℕ → ℝ}

def score (β : ℝ) (k : ℤ) (r t x y : ℕ) :=
  u (weights (bareList k β x y) t) (r+1)

def acrossX (v : 0 ≤ β) (k : ℤ) (y : ℕ) : Cuts where
  F m x := leafLog β k m x y
  W x := bareList k β x y
  D m := bareList k β y m
  row x := bare_valid k x y v
  col m := by
    simp_rw [log_cycle β k m]
    exact bare_valid k y m v

def acrossY (v : 0 ≤ β) (k : ℤ) (x : ℕ) : Cuts where
  F m y := leafLog β k m x y
  W y := bareList k β x y
  D m := bareList k β m x
  row y := bare_valid k x y v
  col m := by
    simp_rw [log_cycle β k m,log_cycle β k x]
    exact bare_valid k m x v

def Window (r t : ℕ) := Set.Icc t (2*size r*t)

lemma multiple (t : ℕ) (a : 0 < m) (b : m ≤ r+1) : m*t ∈ Window r t :=
  ⟨Nat.le_mul_of_pos_left _ a,Nat.mul_le_mul_right _ ((b.trans (size_hi r)).trans
    (Nat.le_mul_of_pos_left _ (by decide)))⟩

lemma horizontal (v : 0 ≤ β) (p : 2 ≤ t) (he : 0 ≤ ε) (e : fee r*ε < 1)
    (a : ∀ m ∈ Window r t, score β k r t y m ≤ ε)
    (b : ∀ m ∈ Window r t, score β k r t m y ≤ ε)
    (l : t ≤ x) (h : x ≤ 4*size r*t) :
    score β k r t x y ≤ fee r*ε :=
  step (acrossX v k y) p he e (fun _ i j => a _ (multiple _ i j))
    (fun _ i j => b _ ⟨i,j⟩) l h

lemma vertical (v : 0 ≤ β) (p : 2 ≤ t) (he : 0 ≤ ε) (e : fee r*ε < 1)
    (a : ∀ m ∈ Window r t, score β k r t m x ≤ ε)
    (b : ∀ m ∈ Window r t, score β k r t x m ≤ ε)
    (l : t ≤ y) (h : y ≤ 4*size r*t) :
    score β k r t x y ≤ fee r*ε :=
  step (acrossY v k x) p he e (fun _ i j => a _ (multiple _ i j))
    (fun _ i j => b _ ⟨i,j⟩) l h

#print axioms multiple
#print axioms horizontal
#print axioms vertical

end YMCS.Five.Exterior.Counts
