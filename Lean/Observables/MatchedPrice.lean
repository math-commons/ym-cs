import MatchedForm

/-!
# Remove the scalar charge at each mesh, including before the degree limit
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical
namespace YMCS.Five.Exterior.Slab.AlongTime
open Torus Torus.ShortTrace LimitRank Torus.ObservationGrid
open YMCS.Marked InfiniteBox
variable {F : Box} {x y z t s K L R ε α μ a b u v w B C : ℝ} {n : ℕ}
variable {P : Period → ℝ} {k : ℤ} {g : ℝ} {l d : ℕ} {S : ℝ}
variable {X Y A : ℕ → ℝ} {f : ℝ → ℝ}
variable {sp : Spectrum F} {V : Spectrum (Stress.rect P)}

open scoped InnerProductSpace ComplexConjugate
open Strip.Cutoff
variable {α₀ w₀ : ℕ → ℝ} {m : ℕ} {H : Strip.Cutoff.Panel}
variable {H' : Strip.Cutoff.Panel} {c δ : ℝ}

lemma price_cancel (H H' : Strip.Cutoff.Panel) (c ε : ℝ) (q : 0 < δ) :
    weights H c δ 0 ^ 9 ≤ exp (9*ε) * weights H' (9*c) δ 0 ↔
      Strip.Cutoff.raw H 0 ^ 9 ≤ exp (9*ε*δ) * Strip.Cutoff.raw H' 0 := by
  have v : ∀ J : Strip.Cutoff.Panel, ∀ z : ℝ,
      weights J z δ 0 ^ δ = exp (-z)*Strip.Cutoff.raw J 0 := by
    intro J z
    rw [Strip.Cutoff.weights,← rpow_mul (mul_nonneg (exp_pos _).le (raw_nn ..)),
      one_div_mul_cancel q.ne',rpow_one]
  rw [← rpow_le_rpow_iff (pow_nonneg (weights_nn ..) _) (mul_nonneg (exp_pos _).le
    (weights_nn ..)) q,← rpow_natCast_mul (weights_nn ..),mul_comm _ δ,
    rpow_mul_natCast (weights_nn ..),Real.mul_rpow (exp_pos _).le (weights_nn ..),
    v,v,← Real.exp_mul,mul_pow,← exp_nat_mul,Nat.cast_ofNat,mul_left_comm (exp (9*ε*δ)),
    show 9*(-c) = -(9*c) by ring,mul_le_mul_iff_right₀ (exp_pos _)]

theorem replicate_form_iff (q : 0 < δ) (j : 0 < weights H' (9*c) δ 0) :
    Replicate H H' δ ε ↔ weights H c δ 0 ^ 9 ≤ exp (9*ε) * weights H' (9*c) δ 0 := by
  rw [price_cancel _ _ _ _ q]
  exact ⟨Replicate.raw,replicate_of_raw (card_of_positive q j)⟩

variable {T : Tower (spacing L) w₀ g k L 1 1} {T' : Tower (spacing L) w₀ g k L 3 3}

lemma matched_charge (u : 0 < L) (i : ℕ) :
    T'.list i 0 = weights (T'.panel i) (9*charge (spacing L) w₀ L i) (spacing L i/L) 0 := by
  rw [Tower.list,charge,triple_ticks u,single_ticks u,triple_price (Nat.succ_pos i)]

theorem Replicate.priced (u : 0 < L) (i : ℕ)
    (h : Replicate (T.panel i) (T'.panel i) (spacing L i/L) ε) :
    T.list i 0 ^ 9 ≤ exp (9*ε)*T'.list i 0 := by
  rw [matched_charge u]
  exact (price_cancel _ _ (charge (spacing L) w₀ L i) ε
    (div_pos (spacing_pos u i) u)).mpr h.raw

theorem replicate_of_priced (u : 0 < L) (i : ℕ) (y : 0 < T'.list i 0)
    (h : T.list i 0 ^ 9 ≤ exp (9*ε)*T'.list i 0) :
    Replicate (T.panel i) (T'.panel i) (spacing L i/L) ε := by
  rw [matched_charge u] at y h
  exact (replicate_form_iff (div_pos (spacing_pos u i) u) y).mpr h

#print axioms price_cancel
#print axioms replicate_form_iff
#print axioms matched_charge
#print axioms Replicate.priced
#print axioms replicate_of_priced

end YMCS.Five.Exterior.Slab.AlongTime
