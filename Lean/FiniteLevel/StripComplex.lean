import StripSamples
/-!
# Normal convergence with bounded numbers of occupied dates
-/
set_option autoImplicit false
noncomputable section
open MeasureTheory Finset Matrix Filter
open scoped Topology ComplexConjugate Classical ComplexOrder MatrixOrder
namespace YMCS.Marked.FiniteLevel.Flow.Strips
open Torus Torus.Rigid Torus.Bridge
open WilsonSlice TimeCycle Plane Strip
open Torus.Vacuum.Forest.Coupling
open Chart (dim height)
open LengthChange
variable {N : Shape} {a b j r s l n m t : ℕ} {β : ℝ} {k : ℤ}
variable {I J S R : Type} [Fintype I] [Fintype J] [Fintype S] [Fintype R]
variable {F : AllMat (Row N) → Mat J} {p : 0 ≤ β} {h : Amplifies (fun z => z^l) F}
open FiveBox FiveBox.SiteCut FiveBox.LocalDet Torus.Vacuum.Forest
open Physical
variable {C D c δ : ℝ}
open Torus.ObservationGrid
variable {ι : Type} {lmt : Filter ι} {W M : ι → Shape} {b₀ : ι → ℝ} {L H K : Period}
variable {a₀ a₁ u v : ι → ℕ} {x : ℝ}
open Seam (tilt velocity mixed residual attenuation)

lemma regular (q : Family lmt W b₀ L) (p : Prices 1 D) (k : ℤ) (hr : 0 < x)
    (A : ∀ i, Packets (W i) m) :
    Micro.Vanishing lmt
      (fun i => attenuation (b₀ i) k (Seam.witness (A i).val)
        (Real.exp (30*x*Real.exp (Mirror.fee k D)))) (fun _ => x) := by
  refine ⟨?_,fun t a v δ e => ?_⟩
  · filter_upwards [q.prepaid,q.large.eventually (eventually_ge_atTop (2*x))]
      with i u y using disk u p k hr y (A i).val
  let B := Real.exp (30*x*Real.exp (Mirror.fee k D))
  have w : 0 < B := Real.exp_pos _
  have y : |x*t| ≤ x := by rw [abs_of_pos (mul_pos hr a)]; nlinarith
  filter_upwards [samples q k m hr.le (mul_pos e w)] with i h
  refine ⟨t,by rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos a],?_⟩
  change ‖attenuation (b₀ i) k (Seam.witness (A i).val) B ((x:ℂ)*t)‖ < δ
  rw [attenuation,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos w,div_lt_iff₀ w,
    ← Complex.ofReal_mul]
  exact h (x*t) y (A i)

theorem compact (q : Family lmt W b₀ L) (k : ℤ) (m : ℕ) (p : 0 ≤ C) (a : 0 < δ) :
    ∀ᶠ i in lmt, ∀ A : Packets (W i) m, ∀ z : ℂ, ‖z‖ ≤ C →
      ‖mixed (b₀ i) k (Seam.witness A.val) 0 z - expectation (b₀ i) k (Layer.eval A.val)‖ < δ := by
  obtain ⟨D,d⟩ := prices (by norm_num : (0:ℝ) < 1)
  let t := 2*C+1
  have hr : 0 < t := by unfold t; positivity
  let B := Real.exp (30*t*Real.exp (Mirror.fee k D))
  have w : 0 < B := Real.exp_pos _
  refine Seam.uniformize (fun _ => inferInstance) ?_
  intro A
  filter_upwards [(regular q d k hr A).interior (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num) (div_pos a w)] with i h z u
  have v : ‖attenuation (b₀ i) k (Seam.witness (A i).val) B z‖ < δ / B :=
    h z (u.trans (by unfold t; linarith))
  rw [attenuation,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos w,
    div_lt_div_iff_of_pos_right w] at v
  exact v

theorem powers (q : Family lmt W b₀ L) (k : ℤ) (m : ℕ) (o : 0 < n) (a : 0 < δ) :
    ∀ᶠ i in lmt, ∀ A : History (W i), (dates A).card ≤ m →
      ‖expectation (b₀ i) k (fun U => Layer.eval A U * source k (b₀ i) U ^ n)‖ < δ := by
  obtain ⟨t,p,g⟩ := Physical.choice a o
  filter_upwards [q.parity,compact q k m p.le one_pos] with i h u A y
  change ‖expectation (b₀ i) k (fun U => Seam.witness A U * source k (b₀ i) U ^ n)‖ < δ
  rw [← Seam.mixed_power]
  refine lt_of_le_of_lt (Mirror.Perturb.cauchy p n
    (fun z _ => (Seam.differential _ _ _ 0 z).differentiableAt) ?_) g
  intro z v
  have b := (norm_sub_norm_le _ _).trans_lt (u ⟨A,y⟩ z v)
  dsimp only at b
  linarith only [b,Layer.expectation_bound h (b₀ i) k A]

#print axioms regular
#print axioms compact
#print axioms powers

end YMCS.Marked.FiniteLevel.Flow.Strips
