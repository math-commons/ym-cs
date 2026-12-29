import LateralOrdinary

/-!
# A summable upper drift including changes of a single tick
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

variable {v w : ℕ}

open Pressure (latticePressure fixed_lattice perSite perSite_laws two_pos_nat)

variable {J N : ℕ}

def toll (r : ℕ) (M : ℝ) (t : ℕ) := 15*log (r+1:ℝ)*exp (-(stretch r M*t))

lemma toll_nn (r : ℕ) (M : ℝ) (t : ℕ) : 0 ≤ toll r M t :=
  mul_nonneg (mul_nonneg (by norm_num) (log_nonneg (by simp))) (exp_pos _).le

lemma RangeCost.edge (g : RangeCost β k r t J) (a : t ≤ m) (b : x ∈ Set.Icc t J)
    (c : y ∈ Set.Icc t J) (d : m ≤ s) (v : (s:ℝ)-m ≤ C) :
    (J:ℝ)*(excessAt β k s x y - excessAt β k m x y) ≤ C*(5*log (r+1:ℝ)) := by
  have f := Lattice.error_anti g.nn (g.floor.trans a) d k x y
  have p : 0 ≤ log (r+1:ℝ) := log_nonneg (by simp)
  rw [excess_line,excess_line β k m]
  calc
    _ ≤ (s-(m:ℝ)) * ((J:ℝ)*slope β k x y) := by
      linarith only [mul_le_mul_of_nonneg_left f (Nat.cast_nonneg (α:=ℝ) J)]
    _ ≤ _ := (mul_le_mul_of_nonneg_left (g.slope_le b c)
      (sub_nonneg.mpr (Nat.cast_le.mpr d))).trans
        (mul_le_mul_of_nonneg_right v (by positivity))

lemma RangeCost.compare (g : RangeCost β k r t J) (e : exp (stretch r M*t)*t ≤ (J:ℝ))
    (p : t ≤ a) (q : t ≤ b) (v : t ≤ c)
    (d : a ≤ x) (f : b ≤ y) (h : c ≤ s) (w : x ≤ J) (l : y ≤ J) (m : s ≤ J)
    (u₁ : (x:ℝ)-a ≤ C) (u₂ : (y:ℝ)-b ≤ C) (u₃ : (s:ℝ)-c ≤ C) :
    (t:ℝ)*(excessAt β k x y s - excessAt β k a b c) ≤ C*toll r M t := by
  have i := g.edge p ⟨q,f.trans l⟩ ⟨v,h.trans m⟩ d u₁
  have j := g.edge q ⟨v,h.trans m⟩ ⟨p.trans d,w⟩ f u₂
  have k₀ := g.edge v ⟨p.trans d,w⟩ ⟨q.trans f,l⟩ h u₃
  rw [← excess_rotate β k x y c,← excess_rotate β k x b c] at j
  rw [excess_rotate β k s x y,excess_rotate β k c x y] at k₀
  have z : (J:ℝ)*(excessAt β k x y s - excessAt β k a b c) ≤ C*(15*log (r+1:ℝ)) := by
    linarith only [i,j,k₀]
  have r₀ : 0 ≤ C := (sub_nonneg.mpr (Nat.cast_le.mpr d)).trans u₁
  rcases le_total (excessAt β k x y s) (excessAt β k a b c) with a|a
  · exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr a)).trans
      (mul_nonneg r₀ (toll_nn ..))
  have y := (mul_le_mul_of_nonneg_right e (sub_nonneg.mpr a)).trans z
  rw [toll,exp_neg,← mul_assoc,← div_eq_mul_inv,le_div_iff₀ (exp_pos _)]
  linarith only [y]

#print axioms toll_nn
#print axioms RangeCost.edge
#print axioms RangeCost.compare

end YMCS.Five.Exterior.Counts
