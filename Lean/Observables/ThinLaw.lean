import ThinEntropy

/-!
# Three ways to transfer a lower estimate between cut laws
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical
namespace YMCS.Five.Exterior.OneSquare.Thin
open Torus Torus.ShortTrace
variable {p r j n : ℕ} {δ ε C t x y R : ℝ} {F : Box}
variable {s b h T L : ℝ} {f g : ℝ → ℝ} {X : ℕ → ℝ}
variable {ι : Type} {U : Ultrafilter ι}


open Slab LimitRank Torus.ObservationGrid
open YMCS.Marked
variable {P : Period → ℝ} {k : ℤ} {g₂ S z M : ℝ} {l d : ℕ}

variable {N V u B : ℝ} {w : ℕ → ℝ}
variable {m : ℕ}

open Strip.Cutoff Slab.Integrated Slab.AlongTime.Window
open scoped InnerProductSpace ComplexConjugate
variable {α prices : ℕ → ℝ} {H : Strip.Cutoff.Panel}
variable {T₀ : Tower α prices g₂ k R 2 2}

variable {κ : Type} [Fintype κ] {ρ ν Y : κ → ℝ} {a c v : ℝ}

def Transfers (ρ ν : κ → ℝ) (b u : ℝ) :=
  ∀ Y : κ → ℝ, (∀ i, 0 ≤ Y i ∧ Y i ≤ 1) → b ≤ mean ν Y → u ≤ mean ρ Y

lemma bounded_density (d : ∀ i, a*ν i ≤ ρ i) (p : 0 ≤ a) (b : ℝ) :
    Transfers ρ ν b (a*b) := by
  intro Y h e
  refine (mul_le_mul_of_nonneg_left e p).trans ?_
  rw [mean,mul_sum]
  exact sum_le_sum fun i _ => by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (d i) (h i).1

theorem entropy_bound (h : Law ρ) (j : Law ν) (d : Dominated ρ ν) (p : 0 < a)
    (e : 1 + (exp a-1)*u ≤ exp (a*b-cost ρ ν)) : Transfers ρ ν b u := by
  intro Y f z
  have q : 1 < exp a := one_lt_exp_iff.mpr p
  have y := change_law h j d (fun i => a*Y i)
  have v : mean ν (fun i => a*Y i) = a*mean ν Y := by
    rw [mean,mean,mul_sum]
    exact sum_congr rfl fun i _ => by ring
  rw [v] at y
  have t : mean ρ (fun i => exp (a*Y i)) ≤ 1+(exp a-1)*mean ρ Y := by
    refine le_trans (sum_le_sum (s:=univ) fun i _ => mul_le_mul_of_nonneg_left
      (chord (Y i) (f i).1 (f i).2 a) (h.pos i)) ?_
    simp only [mul_add,mul_one,sum_add_distrib,h.total,mean,mul_sum]
    exact le_of_eq (congrArg (fun x => 1+x) (sum_congr rfl fun i _ => by ring))
  have l := e.trans ((exp_le_exp.mpr (sub_le_sub (mul_le_mul_of_nonneg_left z p.le) le_rfl)).trans (y.trans t))
  exact le_of_mul_le_mul_left (le_of_add_le_add_left l) (sub_pos.mpr q)

theorem entropy_flat (h : Law ρ) (j : Law ν) (d : Dominated ρ ν)
    (p : 0 < b) (v : 0 ≤ C) (e : cost ρ ν ≤ C) :
    Transfers ρ ν b (exp (-((C+1)/b))) := by
  let a := (C+1)/b
  have w : 0 < a := by unfold a; positivity
  refine entropy_bound h j d w ?_
  have t : 1 ≤ a*b-cost ρ ν := by rw [show a*b = C+1 from div_mul_cancel₀ _ p.ne'];linarith
  have z : exp a*exp (-a) = 1 := by rw [← exp_add,add_neg_cancel,exp_zero]
  change 1+(exp a-1)*exp (-a) ≤ exp (a*b-cost ρ ν)
  linarith only [z,t,add_one_le_exp (a*b-cost ρ ν),exp_pos (-a)]

theorem second_moment (h : Law ρ) (W : κ → ℝ) (d : ∀ i, ν i = ρ i * W i)
    (p : 0 ≤ b) (v : 0 < C) (e : mean ρ (fun i => W i ^ 2) ≤ C) :
    Transfers ρ ν b (b^2/C) := by
  intro Y f z
  have a : 2*b*C*mean ν Y ≤ b^2*mean ρ (fun i => W i^2) + C^2*mean ρ Y := by
    simp only [mean,mul_sum,← sum_add_distrib]
    refine sum_le_sum fun i _ => ?_
    rw [d i]
    have y := f i
    have w := sq_nonneg (b*W i-C*Y i)
    have t := mul_nonneg (sq_nonneg C) (mul_nonneg y.1 (sub_nonneg.mpr y.2))
    have k : 2*b*C*(W i*Y i) ≤ b^2*W i^2 + C^2*Y i := by linarith only [w,t]
    linarith only [mul_le_mul_of_nonneg_left k (h.pos i)]
  rw [div_le_iff₀ v]
  apply le_of_mul_le_mul_left _ v
  linarith only [a,mul_le_mul_of_nonneg_left z (show 0 ≤ 2*b*C by positivity),
    mul_le_mul_of_nonneg_left e (sq_nonneg b)]

#print axioms bounded_density
#print axioms entropy_bound
#print axioms entropy_flat
#print axioms second_moment

end YMCS.Five.Exterior.OneSquare.Thin
