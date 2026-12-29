import CloverShellTailRapid
/-! Recover the original field expectation to arbitrary order after changing both numerator and denominator. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate
namespace YMCS.Marked.Shell
open Torus Torus.Rigid Cyclic
open Stencil Replicas
variable {N M : Shape} {β a g R : ℝ} {k : ℤ} {n : ℕ}

open scoped Classical
open Torus.Vacuum Torus.Vacuum.Comparison Torus.Vacuum.Forest.Repeated
open Torus.Vacuum.Slice.Continuation.Combined.Axial RegularCover
namespace MarkFlow
variable {l : ℕ+} {τ F D γ ε K μ : ℝ} {p : Setup l τ k}
variable {J I : Laws M} {m : ℕ}
open Torus.Cells Torus.Vacuum.Slice.Continuation
variable {W : Laws N} {T : Field N → ℂ}
variable {A : Channel N M} {t : ℝ} {u v : Field N → ℝ}
open Unpaired
variable {q : Mesh 1} {L : Period}
variable {ι : Type*} {G : Filter ι} {Q R₂ : ι → Mesh 1}
variable {m₀ : ℕ+} {B C E K₀ σ D₀ V ρ : ℝ}
open Torus.ObservationGrid (Recipe)
variable {Z₁ Z₂ : ℂ} {j : ℕ} {s : Mesh 1}
variable {A₁ : Channel q.sides M} {A₂ : Channel s.sides M}
variable {T₁ : Field q.sides → ℂ} {T₂ : Field s.sides → ℂ}
variable {d : ℝ} {u₀ : Comparison.Budget}
variable {θ : ℝ} {o : Mesh 1}
variable {H₀ : ℕ} {P₀ : ℝ}
variable {p₀ : Setup l τ 0} {X : Samples n}

lemma quotient_estimate {u v w : ℂ} {a : ℝ} (pos : 0 < a) (small : a ≤ 1)
    (e : a^j * ‖u‖ ≤ C) (pC : 0 ≤ C)
    (h : ‖u - v‖ ≤ a^(j+n+1)) (t : ‖w-1‖ ≤ a^(j+n+1))
    (b : 2*(C+1)*a ≤ 1) : ‖u-v/w‖ ≤ a^n := by
  have y : a^(j+n+1) ≤ a := by
    rw [pow_succ]
    exact mul_le_of_le_one_left pos.le (pow_le_one₀ pos.le small)
  have g := norm_sub_norm_le (1:ℂ) w
  rw [norm_one,norm_sub_rev] at g
  have p : (1:ℝ)/2 ≤ ‖w‖ := by nlinarith [t.trans y]
  have f := norm_pos_iff.mp (lt_of_lt_of_le (by norm_num : (0:ℝ) < 1/2) p)
  rw [← mul_div_cancel_right₀ u f,← sub_div,norm_div,div_le_iff₀ (norm_pos_iff.mpr f)]
  rw [show u*w-v = (u-v) + (w-1)*u by ring]
  refine (norm_add_le ..).trans ?_
  rw [norm_mul]
  refine (add_le_add h (mul_le_mul_of_nonneg_right t (norm_nonneg _))).trans ?_
  calc
    _ = (a^j + a^j * ‖u‖)*a*a^n := by rw [pow_succ,pow_add]; ring
    _ ≤ (1+C)*a*a^n := by
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (add_le_add (pow_le_one₀ pos.le small) e) pos.le) (pow_nonneg pos.le _)
    _ ≤ _ := by rw [mul_comm (a^n)]; gcongr; linarith only [p,b]

theorem Rapid.quotient {u v w : ι → ℂ} (x : Tendsto Q G (approach thermalNode L))
    (g : Rapid Q G (fun i => u i - v i)) (h : Rapid Q G (fun i => w i - 1))
    (pC : 0 ≤ C) (e : ∀ᶠ i in G, (Q i).a^j * ‖u i‖ ≤ C) :
    Rapid Q G (fun i => u i - v i / w i) := by
  intro b
  have y := (spacing L).comp x
  have z := y.const_mul (2*(C+1))
  rw [mul_zero] at z
  filter_upwards [e,g (j+b+1),h (j+b+1),y.eventually (gt_mem_nhds zero_lt_one),
    z.eventually (gt_mem_nhds zero_lt_one)] with i U V W a m
  exact quotient_estimate (Q i).pos a.le U pC V W m.le

end MarkFlow

end YMCS.Marked.Shell
end
