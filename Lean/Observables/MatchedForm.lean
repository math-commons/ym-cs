import MatchedSides

/-!
# One upper form and one unit trial give a price-free top-weight comparison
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

def Replicate (H H' : Strip.Cutoff.Panel) (δ ε : ℝ) :=
  ∃ (m : ℕ) (B : ℝ) (v : Slab.V H'), 0 < m ∧ 0 ≤ B ∧ FormBound H m B ∧ ‖v‖=1 ∧
    B^9 ≤ exp (9*ε*(δ*m))*(⟪v,tick H' m v⟫_ℂ).re

lemma Replicate.raw (h : Replicate H H' δ ε) :
    Strip.Cutoff.raw H 0 ^ 9 ≤ exp (9*ε*δ) * Strip.Cutoff.raw H' 0 := by
  obtain ⟨m,B,v,q,b,u,e,w⟩ := h
  have a := tick_rayleigh H' m v
  rw [e,one_pow,mul_one] at a
  have l := (pow_le_pow_left₀ (pow_nonneg (raw_nn H 0) m)
    ((form_iff q b).mp u) 9).trans (w.trans (mul_le_mul_of_nonneg_left a (exp_pos _).le))
  apply (pow_le_pow_iff_left₀ (pow_nonneg (raw_nn ..) _)
    (mul_nonneg (exp_pos _).le (raw_nn ..)) q.ne').mp
  rw [mul_pow,← exp_nat_mul,← pow_mul,mul_comm 9 m,pow_mul,
    show (m:ℝ)*(9*ε*δ) = 9*ε*(δ*m) by ring]
  exact l

theorem replicate_of_raw (j : 0 < Fintype.card H'.J)
    (h : Strip.Cutoff.raw H 0 ^ 9 ≤ exp (9*ε*δ) * Strip.Cutoff.raw H' 0) :
    Replicate H H' δ ε := by
  let i := listing H' ⟨0,j⟩
  refine ⟨1,_,frame H' i,one_pos,raw_nn H 0,(form_iff one_pos (raw_nn H 0)).mpr
    (le_of_eq (pow_one _)), (frame H').orthonormal.1 i,?_⟩
  rw [tick_eigen,inner_smul_right,inner_self_eq_norm_sq_to_K,(frame H').orthonormal.1 i]
  simpa only [Nat.cast_one,RCLike.ofReal_eq_complex_ofReal,Complex.ofReal_one,one_pow,mul_one,
    pow_one,Complex.ofReal_re,Strip.Cutoff.raw,pad,dif_pos j,i] using h

#print axioms Replicate.raw
#print axioms replicate_of_raw

end YMCS.Five.Exterior.Slab.AlongTime
