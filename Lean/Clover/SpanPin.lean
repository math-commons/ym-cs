import SpanMesh
/-!
# One bounded end pins a whole ray of rounded thermal counts
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical
namespace YMCS.Marked.FiniteLevel.WindowTest
open Torus Torus.ObservationGrid Five Five.Exterior Five.Exterior.Slab InfiniteBox
open FiveBox
open Torus.ShortTrace (Padded)
variable {B : Schedule} {l j t x y a b c i s n m r Q d : ℕ}
variable {U : Modes} {F : Logs} {p q u v ε : ℝ}
variable {L : ℕ} {C z : ℝ} {w Z : ℕ → ℝ}

open FiveBox.ConvexMesh
variable {f : ℕ → ℝ} {N H : ℕ}
open Corner (Edge Within)

lemma increase (w : z ≤ p+1/2) : exp z ≤ 2*exp p := by
  have a := exp_le_exp.mpr w
  rw [exp_add,mul_comm] at a
  exact a.trans (mul_le_mul_of_nonneg_right
    (by linarith only [Five.exp_estimate (show (0:ℝ) ≤ 1/2 by norm_num) le_rfl]) (exp_pos _).le)

lemma single (c : Rounds p q L ε)
    (a : 2*exp p ≤ C) (u : 0 < L) (e : 0 ≤ ε)
    (s : 512*ε*C ≤ 1) (t : 1 ≤ C) (step : 4*|q-p| * C ≤ L) :
    |p-q| ≤ 100*ε := by
  obtain ⟨d,v,h⟩ := c 0 (by omega)
  rw [ray_left] at h
  have f : 512*ε ≤ 1 :=
    (le_mul_of_one_le_right (by positivity) t).trans s
  have control {i : ℕ} (g : |ray p q L i - log d| ≤ 50*ε) :
      ray p q L i ≤ p+100*ε := by
    linarith only [abs_le.mp g,abs_le.mp h]
  have pin (i : ℕ) (w : i ≤ L) : |ray p q L i - log d| ≤ 50*ε := by
    induction i with
    | zero => rwa [ray_left]
    | succ i ih =>
      have pre := ih (by omega)
      have b : |ray p q L (i+1) - ray p q L i| * C ≤ 1/4 := by
        rw [ray_step,abs_div,abs_of_nonneg (by positivity : (0:ℝ) ≤ L),div_mul_eq_mul_div]
        exact (div_le_iff₀ (Nat.cast_pos.mpr u)).mpr (by linarith only [step])
      have g := (le_mul_of_one_le_right (abs_nonneg _) t).trans b
      have first := (increase (by linarith only [control pre,f] : ray p q L i ≤ p+1/2)).trans a
      have second := (increase
        (by linarith only [control pre,f,(abs_le.mp g).2] : ray p q L (i+1) ≤ p+1/2)).trans a
      obtain ⟨j,k,r⟩ := c (i+1) w
      have d₁ := abs_le.mp (rounded_exp first e s t v pre)
      have d₂ := abs_le.mp (rounded_exp second e s t k r)
      have d₃ := abs_le.mp ((exp_lip second first).trans b)
      have m : j = d := eq_nat (abs_lt.mpr
        ⟨by linarith only [d₁,d₂,d₃],by linarith only [d₁,d₂,d₃]⟩)
      exact m ▸ r
  have k := pin L le_rfl
  rw [ray_right _ _ u] at k
  exact abs_le.mpr ⟨by linarith only [abs_le.mp h,abs_le.mp k],
    by linarith only [abs_le.mp h,abs_le.mp k]⟩

#print axioms single

end YMCS.Marked.FiniteLevel.WindowTest
