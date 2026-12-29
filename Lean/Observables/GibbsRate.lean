import GibbsExact

/-!
# Comparing per-tick and physical deficits
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical
namespace YMCS.Five.Exterior.OneSquare.Gibbs
open Torus Torus.ShortTrace
variable {p r j n : ℕ} {δ ε C t x y R : ℝ} {F : Box}
variable {s b h T L : ℝ} {f g : ℝ → ℝ} {X : ℕ → ℝ}
variable {ι : Type} {U : Ultrafilter ι}


open Slab LimitRank Torus.ObservationGrid
open YMCS.Marked
variable {P : Period → ℝ} {k : ℤ} {g₂ S z M : ℝ} {l d : ℕ}

variable {N u B : ℝ} {w : ℕ → ℝ}
variable {m : ℕ}

open Slab.AlongTime.Pressure
open LimitRank (dens)
variable {A D K a c : ℝ} {G : ι → Box} {v v' : ι → ℝ}

variable {w₀ : ι → ℝ}

variable {μ : ℝ} {V₀ : Spectrum (Stress.rect P)}

open Strip.Cutoff Slab.Integrated
open scoped InnerProductSpace ComplexConjugate
variable {α prices : ℕ → ℝ} {H : Strip.Cutoff.Panel}
  {T₀ : Tower α prices g₂ k R x y} {q : ℝ}
  {E : Type} [AddCommGroup E] [Module ℂ E] {π₀ : Slab.V H →ₗ[ℂ] E}

variable {W : ℕ → ℕ → ℝ} {t₀ : ℕ → ℝ}

def target (m : ℕ) (B : ℝ) := 1-B/m

lemma target_nn (i : 0 < m) (p : B ≤ m) : 0 ≤ target m B :=
  sub_nonneg.mpr ((div_le_one (by exact_mod_cast i : 0 < (m:ℝ))).mpr p)

lemma target_pow (i : 0 < m) (p : B ≤ m) : target m B ^ m ≤ exp (-B) := by
  have e := pow_le_pow_left₀ (target_nn i p) (show target m B ≤ exp (-B/m) by
    unfold target
    rw [neg_div]
    linarith only [add_one_le_exp (-(B/m))]) m
  rwa [← exp_nat_mul,mul_div_cancel₀ _ (by positivity : (m:ℝ) ≠ 0)] at e

lemma squeeze (v : 0 ≤ x) (w : 2*x ≤ 1) : exp (-(2*x)) ≤ 1-x := by
  rw [exp_neg,inv_le_iff_one_le_mul₀ (exp_pos _)]
  have h := mul_le_mul_of_nonneg_right (add_one_le_exp (2*x)) (by linarith : 0 ≤ 1-x)
  nlinarith only [h,mul_nonneg v (sub_nonneg.mpr w)]

lemma target_lower (i : 0 < m) (a : 0 ≤ B) (p : 2*B ≤ m)
    (v : q^m ≤ exp (-(2*B))) : q ≤ target m B := by
  have d : 0 < (m:ℝ) := by exact_mod_cast i
  have c := squeeze (div_nonneg a d.le) (by rw [← mul_div_assoc,div_le_one d];exact p)
  apply le_trans _ c
  apply le_of_pow_le_pow_left₀ i.ne' (exp_pos _).le
  rw [← exp_nat_mul,show (m:ℝ) * -(2*(B/m)) = -(2*B) by field_simp]
  exact v

#print axioms target_nn
#print axioms target_pow
#print axioms squeeze
#print axioms target_lower

end YMCS.Five.Exterior.OneSquare.Gibbs
