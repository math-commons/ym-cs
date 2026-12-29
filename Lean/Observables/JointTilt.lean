import BandTwoBare

/-!
# Rescaling to equal first and second power sums without prescribing a rank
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

def tilt (f : ℝ → ℝ) (t : ℝ) := f t - f (2*t)
def row (f : ℝ → ℝ) (X : ℕ → ℝ) (t : ℝ) (i : ℕ) := exp (tilt f t) * X i^t
def powerSum (f : ℝ → ℝ) (t : ℝ) (n : ℕ) := exp (f (n*t) + n*tilt f t)

lemma row_sum (h : HeatList f X) (a : 0 < t) (b : 0 < n) :
    HasSum (fun i => row f X t i ^ n) (powerSum f t n) := by
  have j : 0 < (n:ℝ) := by exact_mod_cast b
  have w := (h.2.2 _ (mul_pos j a)).mul_left (exp (tilt f t)^n)
  rw [powerSum,add_comm,exp_add,exp_nat_mul]
  simp only [row,mul_pow]
  have v (i : ℕ) : X i ^ ((n:ℝ)*t) = (X i^t)^n := by
    rw [mul_comm,Real.rpow_mul (h.1 _),rpow_natCast]
  simp_rw [v] at w
  exact w

lemma row_base (h : HeatList f X) (a : 0 < t) :
    HasSum (row f X t) (Stress.effective f t) ∧
    HasSum (fun i => row f X t i ^ 2) (Stress.effective f t) := by
  have x := row_sum h a (by decide : 0 < 1)
  have y := row_sum h a (by decide : 0 < 2)
  simp only [pow_one,powerSum,tilt,Nat.cast_one,one_mul,Nat.cast_ofNat] at x y
  rw [show f t+(f t-f (2*t))=2*f t-f (2*t) by ring] at x
  rw [show f (2*t)+2*(f t-f (2*t))=2*f t-f (2*t) by ring] at y
  exact ⟨x,y⟩

def drift (f : ℝ → ℝ) (t : ℝ) := 2*f t - 3*f (2*t) + f (2*(2*t))

lemma row_exp (f : ℝ → ℝ) (t : ℝ) :
    powerSum f t 4 = Stress.effective f t * exp (drift f t) ∧
    powerSum f t 8 = Stress.effective f t * exp (3*drift f t + drift f (2*t)) := by
  simp only [powerSum,tilt,Stress.effective,drift,← exp_add]
  push_cast
  constructor <;> congr 1 <;> ring_nf

#print axioms row_sum
#print axioms row_base
#print axioms row_exp

end YMCS.Five.Exterior.Slab.Band
