import RatePace
/-!
# Return to the square at order two once the profile is small
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical
namespace YMCS.Marked.FiniteLevel.Rectangle.Quant
open Torus Torus.ShortTrace Torus.ObservationGrid
open Five Five.Exterior Five.Exterior.LimitRank Five.Exterior.Slab InfiniteBox
open Stress.Time (share scale_list tail_power)
variable {F : Box} {x y z t s K L R ε δ α μ : ℝ} {n : ℕ}
variable {P : Period → ℝ} {k : ℤ} {g : ℝ} {X : ℕ → ℝ} {f : ℝ → ℝ}
variable {l d : ℕ} {S : ℝ}
variable {a b c h p q r u v w : ℝ}

variable {m d₀ A B C H D E G U : ℝ}
lemma pair_two (i : Valid v) : powerPair 2 v = (1+v^2)/(1+v)^2 := by
  rw [norm_pair i,Real.rpow_two,Real.rpow_two]

lemma of_two (g : Wins F t 2 v) (i : Valid v) : Slab.defect F t ≤ 2*v := by
  rw [defect_eq]
  refine (sub_le_sub_left g _).trans ?_
  have u := i.1
  rw [pair_two i,sub_le_comm,le_div_iff₀ (by positivity)]
  linarith only [sq_nonneg v,pow_nonneg u 3]

lemma exit (i : 1 < a) (k : a ≤ 2) (h : Trace F) (p : 0 < t)
    (u : Room a 3 (1/8) v) (g : Wins F t a v) :
    Slab.defect F t ≤ 18*v := by
  have b := one_pos.trans i
  have j : 1 ≤ 2/a := (le_div_iff₀ b).mpr (by linarith)
  have l : 2/a ≤ 3*(1-2*(1/8)) := (div_le_iff₀ b).mpr (by linarith)
  obtain ⟨m,z,y,d,e⟩ := u.edges i j (by norm_num) l
  have r := widen h p i j m z g d e
  rw [mul_div_cancel₀ _ b.ne'] at r
  have w : Wins F t 2 (3^2*v) :=
    dilate (h.lists (by positivity) (by positivity)).choose_spec p y i k r
  linarith only [of_two w y]

#print axioms pair_two
#print axioms of_two
#print axioms exit
end YMCS.Marked.FiniteLevel.Rectangle.Quant
