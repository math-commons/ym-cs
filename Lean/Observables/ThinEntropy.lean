import ThinTrial

/-!
# A change of cut probabilities with a finite entropy cost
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

def cost (ρ ν : κ → ℝ) := ∑ i, ν i * log (ν i / ρ i)
def Dominated (ρ ν : κ → ℝ) := ∀ i, 0 < ν i → 0 < ρ i
def mean (ρ Y : κ → ℝ) := ∑ i, ρ i * Y i

lemma expense {x y : ℝ} (u : 0 ≤ x) (w : 0 ≤ y) (d : 0 < y → 0 < x) (z c : ℝ) :
    exp c * (y + (y*z-y*log (y/x))-y*c) ≤ x * exp z := by
  rcases w.eq_or_lt with h|p
  · rw [← h]
    simpa using mul_nonneg u (exp_pos z).le
  have i := d p
  have b := mul_le_mul_of_nonneg_left (add_one_le_exp (z-log (y/x)-c))
    (show 0 ≤ exp c*y by positivity)
  refine le_trans (le_of_eq (by ring : exp c * (y+(y*z-y*log (y/x))-y*c) =
    exp c*y*(z-log (y/x)-c+1))) (b.trans_eq ?_)
  rw [exp_sub,exp_sub,exp_log (div_pos p i)]
  field_simp

theorem change_law (h : Law ρ) (j : Law ν) (d : Dominated ρ ν) (Y : κ → ℝ) :
    exp (mean ν Y-cost ρ ν) ≤ mean ρ (fun i => exp (Y i)) := by
  let c := mean ν Y-cost ρ ν
  have b := sum_le_sum (s:=univ) fun i _ => expense (h.pos i) (j.pos i) (d i) (Y i) c
  rw [← mul_sum,sum_sub_distrib,sum_add_distrib,sum_sub_distrib,← sum_mul,j.total] at b
  change exp c * (1 + (mean ν Y - cost ρ ν) - 1*c) ≤ _ at b
  rwa [one_mul,show 1+(mean ν Y-cost ρ ν)-c = 1 by unfold c;ring,mul_one] at b

lemma chord (x : ℝ) (p : 0 ≤ x) (q : x ≤ 1) (a : ℝ) :
    exp (a*x) ≤ 1 + (exp a-1)*x := by
  have h := convexOn_exp.2 (Set.mem_univ 0) (Set.mem_univ a)
    (sub_nonneg.mpr q) p (by ring)
  simp only [smul_eq_mul,mul_zero,zero_add,exp_zero,mul_one] at h
  rw [mul_comm a]
  exact h.trans_eq (by ring)

#print axioms expense
#print axioms change_law
#print axioms chord

end YMCS.Five.Exterior.OneSquare.Thin
