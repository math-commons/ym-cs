import SignedFiveOuterComplex
import SignedFiveGrowth
/-! The global exterior with physical clover normalization, including arbitrary allowed subtractions. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.Shell.LocalPhase
open Torus Torus.Rigid Cyclic Stencil Replicas
open Torus.Bridge.Chart Torus.Vacuum Torus.Vacuum.Comparison
open Unpaired LinkRP
variable {N : Shape} {β : ℝ} {k : ℤ} {L : Period}
variable {r m : ℕ} {F G : Field N → ℂ}


open Torus.Bridge
variable {ι : Type}  {w s d y a b n j : ℕ}
variable {x : ι → Index} {u : ι → Probe} {q : Mesh 1}

variable {f : Probe} {t c l : ℝ} {i : ℕ}

variable {S : Finset (Site N)} {u₁ : Site N → Probe}

open MarkFlow
variable {δ : ℝ}

open Torus.Vacuum.Forest

variable {R E A B : Finset (Site N)}

variable {z : Fin n → Site N} {v : Fin n → Probe} {H : Fin n → Field N → ℂ}

lemma outer_div (β : ℝ) (k : ℤ) (t : ℝ) (F : Field N → ℂ) (b : ℂ) :
    outerMoment β k t (fun U => F U / b) = outerMoment β k t F / b := by
  simp only [outerMoment,signedEvent,Complex.real_smul,← mul_div_assoc,integral_div]
  ring

lemma OuterBoxes.physical (b : OuterBoxes k l c 7 n (j+4*n) q)
    (v : c*MarkFlow.radius (beta 1 q.a/l) ≤ t) (w : Wide q.sides)
    (d : Fin n → ℂ) (a : Fin n → Label) (z : Fin n → Site q.sides)
    (u : ∀ i, ‖d i‖ ≤ beta 1 q.a) :
    ‖outerMoment (beta 1 q.a) k t (physicalWord q d a z)‖ ≤ 8^n*q.a^(j+1) := by
  have h := beta_pos q
  have e := b (fun r => cloverTest (beta 1 q.a) (d r) (a r) (z r))
    (fun r => anchor 3 (z r)) (fun r => (central 3 (z r)).shifted_mark w h (a r) (u r)) t v
  have f : 0 < 2*beta 1 q.a := by positivity
  rw [normalized_word,outer_div,norm_div,norm_pow,Complex.norm_real,Real.norm_of_nonneg f.le,
    div_le_iff₀ (pow_pos f n)] at e
  unfold physicalWord
  rw [outer_div,norm_div,norm_pow,Complex.norm_real,Real.norm_of_nonneg q.pos.le]
  exact (div_le_div_of_nonneg_right e (pow_pos q.pos _).le).trans_eq (scale_cost q n j)

theorem outer_physical (k : ℤ) (h : L ∈ sizes) (p : 0 < l) (y : 0 < c) (n j : ℕ) :
    ∀ᶠ q : Mesh 1 in approach thermalNode L, ∀ t : ℝ, c*MarkFlow.radius (beta 1 q.a/l) ≤ t →
      ∀ (d : Fin n → ℂ) (a : Fin n → Label) (z : Fin n → Site q.sides),
        NaturalChoice k q d a z →
        ‖outerMoment (beta 1 q.a) k t (physicalWord q d a z)‖ ≤ q.a^(j+1) := by
  filter_upwards [outer_boxes k h p y (show 0 < 7 by decide) n (j+1+4*n),
    wide_eventually h,centers_fit k h n,spare_power L (8^n) j] with q b w g u t v d a z f
  exact (b.physical v w d a z (g _ rfl _ _ _ f)).trans u

end YMCS.Marked.Shell.LocalPhase
end
