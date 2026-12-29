import ThirdWidth

/-!
# A rational one-step comparison for the square deficit
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical
namespace YMCS.Five.Exterior.Slab.Third
open Torus Torus.ShortTrace LimitRank Torus.ObservationGrid
variable {F : Box} {x y z t s K L R ε δ α μ : ℝ} {n : ℕ}
variable {P : Period → ℝ} {k : ℤ} {g : ℝ} {X : ℕ → ℝ} {f : ℝ → ℝ}
open YMCS.Marked InfiniteBox
variable {l d : ℕ} {S : ℝ}
variable {a b c e u₀ v₀ : ℝ}

structure Step (x y : ℝ) : Prop where
  start : 27/8*x < 1
  pos : 0 < y
  small : y ≤ 1
  ok : (1-y)^2*(9/4*x)^3 ≤ 2*(y*(1-27/8*x))^2

theorem Step.bound (h : Trace F) (p : 0 < t) (d : defect F t ≤ x) (r : Step x y) :
    defect F (3*t/2) ≤ y := by
  have e := square_odds h p d r.start
  let z := defect F (3*t/2)
  have b : z < 1 := by
    unfold z defect loss miss
    exact sub_lt_self _ (exp_pos _)
  by_contra! w
  have j : y < z := w
  have q := r.pos
  have a : 0 < 1-27/8*x := by linarith only [r.start]
  have i := pow_lt_pow_left₀ (mul_lt_mul_of_pos_right j a) (mul_nonneg q.le a.le) (by decide : (2:ℕ) ≠ 0)
  have k := pow_le_pow_left₀ (sub_nonneg.mpr b.le) (sub_le_sub_left j.le 1) 2
  have n : 0 ≤ x := (nonneg h p (by positivity : 0 < 2*t) (by positivity : 0 < 2*t)).trans d
  have m := mul_le_mul_of_nonneg_right k (show 0 ≤ (9/4*x)^3 by positivity)
  exact (not_le.mpr (mul_lt_mul_of_pos_left i two_pos)) (e.trans (m.trans r.ok))

def chain (M a b : ℕ) : Bool :=
  decide (27*a < 8*M ∧ 0 < b ∧ b ≤ M ∧
    (M-b)^2*(9*a)^3 ≤ 2*M*(b*(8*M-27*a))^2)

theorem chain_step {M a b : ℕ} (p : 0 < M) (h : chain M a b = true) :
    Step ((a:ℝ)/M) ((b:ℝ)/M) := by
  obtain ⟨u,v,w,t⟩ := of_decide_eq_true h
  have t₀ : 27*(a:ℝ) < 8*M := by exact_mod_cast u
  have k : ((M:ℝ)-b)^2*(9*a)^3 ≤ 2*M*(b*(8*M-27*a:ℝ))^2 := by
    have e : (((M-b:ℕ):ℝ))^2*(9*a:ℝ)^3 ≤ 2*(M:ℝ)*(b*((8*M-27*a:ℕ):ℝ))^2 := by
      exact_mod_cast t
    push_cast [Nat.cast_sub w,Nat.cast_sub u.le] at e
    exact e
  refine ⟨?_,by positivity,?_,?_⟩
  · field_simp
    linarith only [t₀]
  · exact (div_le_one (by positivity)).mpr (by exact_mod_cast w)
  field_simp
  linarith only [k]

#print axioms Step.bound
#print axioms chain_step

end YMCS.Five.Exterior.Slab.Third
