import PlateauMesh
/-!
# The five volume-free readings have the same limits with and without a field cutoff
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical
namespace YMCS.Marked.FiniteLevel.Plateau
open Torus Torus.ObservationGrid Five Five.Exterior Five.Exterior.Slab InfiniteBox
open OneSquare OneSquare.Thin LimitRank Torus.ShortTrace
variable {r n m k K i j : ℕ} {x y t s h d D B R C b ε δ z u v : ℝ}
variable {F : Box} {f g : ℝ → ℝ} {X : ℕ → ℝ}
open FiveBox FiveBox.CapSignal
variable {l : ℕ} {P : Period → ℝ} {A : Schedule}
variable {a b c : ℕ}

def reading (L : Logs) (r a b c : ℕ) :=
  exp (L (a,b,c) + (a:ℝ)*b*c*((log r - L (2,2,2))/8))

def Reads (L : ℕ → Logs) (F : Box) (r : ℕ) : Prop :=
  ∀ a b c : ℕ, 0 < a → 0 < b → 0 < c →
    Tendsto (fun j => reading (L j) r a b c) atTop (𝓝 (exp (normalize F r a b c)))

theorem whole_limit (A : Schedule) (p : Candidate 1 l P) (r : ℕ) :
    Reads (A.logs l) (Five.box P A.R) r := by
  intro a b c i h u
  have x := priced_limit A p i h u
  have y := priced_limit (a:=2) (b:=2) (c:=2) A p (by decide) (by decide) (by decide)
  have v := (x.add (((tendsto_const_nhds (x := log r)).sub y).div_const 8
    |>.const_mul ((a:ℝ)*b*c))).rexp
  norm_num only [Nat.cast_ofNat] at v
  have e : normalize (Five.box (relative P A.R) A.R) r = normalize (Five.box P A.R) r := by
    rw [relative,Slab.shift_box,normalize_shift]
  rw [← e]
  refine v.congr' (Eventually.of_forall fun j => ?_)
  dsimp only [reading]
  rw [cancel A l j i h u,cancel A l j (by decide) (by decide) (by decide)]
  push_cast
  congr 1
  ring

theorem Reads.replace {L W : ℕ → Logs} (w : Reads L F r)
    (g : ∀ s, Tendsto (fun j => W j s - L j s) atTop (𝓝 0)) :
    Reads W F r := by
  intro a b c i h u
  have z := ((g (a,b,c)).sub (((g (2,2,2)).div_const 8).const_mul ((a:ℝ)*b*c))).rexp
  rw [zero_div,mul_zero,sub_zero,exp_zero] at z
  have v := (w a b c i h u).mul z
  rw [mul_one] at v
  refine v.congr' (Eventually.of_forall fun j => ?_)
  dsimp only [reading]
  rw [← exp_add]
  congr 1
  ring

theorem cap_limit (A : Schedule) (e : Even A.H) (p : Candidate 1 l P) (r : ℕ) :
    Reads (CapSignal.logs A l) (Five.box P A.R) r :=
  (whole_limit A p r).replace (box_limit A e l)

#print axioms whole_limit
#print axioms Reads.replace
#print axioms cap_limit
end YMCS.Marked.FiniteLevel.Plateau
