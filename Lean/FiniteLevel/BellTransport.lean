import BellWidth
/-!
# Comparing central limit steps in two physical volumes
-/
set_option autoImplicit false
noncomputable section
open Filter Real MeasureTheory Finset
open scoped Topology Classical ComplexConjugate ComplexOrder
namespace YMCS.Marked.FiniteLevel.Flow
open Torus Torus.ObservationGrid Five.Exterior Five.Exterior.Slab InfiniteBox
open OneSquare OneSquare.Thin LimitRank Torus.ShortTrace
open FiveBox FiveBox.CapSignal
open InfiniteBox.FiniteRead.Fusion InfiniteBox.FiniteRead.Fusion.Strong.Eight
open Stencil
variable {N M : Shape} {β x y C δ : ℝ} {k : ℤ} {l n m r j : ℕ} {P : Period → ℝ}
open FiveBox.SiteCut FiveBox.LocalDet Torus.Vacuum.Forest
variable {D c : ℝ}
open Mirror.Perturb Halving
namespace Physical
variable {I : Type} {lmt : Filter I} {W U : I → Shape} {b g : I → ℝ} {L H : Period}
variable {t : ℝ} {z : ℂ} {d : ℕ}

namespace Bell
variable {R h s a w : ℝ}

def Central (lmt : Filter I) (W : I → Shape) (k : ℤ) (b : I → ℝ) (a : ℝ) :=
  Window lmt W k b (fun i => stepAt (W i) (b i) a)

lemma central_at_peak {r : I → ℝ} (q : Family lmt W (fun i => b i * r i) L)
    (e : 0 < w) (j : ∀ᶠ i in lmt, Peak (W i) k (b i) D w (r i)) :
    Central lmt W k (fun i => b i * r i) (knob k D w) := by
  refine ⟨q.good.mono (fun i m => (step_pos _ m.2.pos (knob_pos _ _ e)).le),step_ratio q _,?_⟩
  intro x u
  have y := (Real.tendsto_sqrt_atTop.comp q.large).const_div_atTop (2*x*knob k D w)
  filter_upwards [j,y.eventually (ge_mem_nhds (show 0 < w/4 by positivity))] with i v r'
  exact v.chord_bound u r'

lemma small_chord (u : EvenBox N) (k : ℤ) (b : 0 ≤ β-h) (j : 0 ≤ s) (m : s ≤ h) :
    chord N k β s ≤ 2*chord N k β h := by
  have a := excess_upper u k b (j.trans m) (x:=s) (by rwa [abs_of_nonneg j])
  have y := excess_upper u k b (j.trans m) (x:=-s) (by rwa [abs_neg,abs_of_nonneg j])
  rw [sub_neg_eq_add] at y
  rw [chord_eq]
  linarith only [a,y]

theorem rate_id (N M : Shape) : volumeRate N M = V M / V N := by
  rw [volumeRate,fraction,fraction,add_comm (V M),div_div_div_cancel_right₀
    (add_pos (Vpos _) (Vpos _)).ne']

lemma compare_step (N M : Shape) (v : 0 < β) (e : 0 < a) (m : x/3 ≤ R*√(volumeRate N M)) :
    x * stepAt M β (a/3) ≤ R * stepAt N β a := by
  rw [rate_id,Real.sqrt_div (Vpos M).le] at m
  have l := Real.sqrt_pos.mpr (Vpos N)
  have p := Real.sqrt_pos.mpr (Vpos M)
  unfold stepAt
  field_simp at m ⊢
  linarith only [m]

lemma share {s : ℝ} (p : 0 < s) (e : 0 < x) :
    ∃ R : ℝ, 0 < R ∧ x/3 < R*√s ∧ s*(R^2/4) < x^2/8 := by
  have u := Real.sqrt_pos.mpr p
  refine ⟨x/(2*√s),by positivity,?_,?_⟩
  · field_simp
    linarith
  rw [div_pow,mul_pow,Real.sq_sqrt p.le]
  field_simp
  nlinarith [sq_pos_of_pos e]

#print axioms central_at_peak
#print axioms small_chord
#print axioms rate_id
#print axioms compare_step
#print axioms share
end Bell
end Physical
end YMCS.Marked.FiniteLevel.Flow
