import BellExcess
/-!
# The intensive heat capacity has asymptotically identical values on all calibrated shapes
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

def heat (N : Shape) (k : ℤ) (β : ℝ) := β^2/V N * fluctuation N k β

lemma speed_eq (N : Shape) (k : ℤ) (β a : ℝ) :
    speed N k β (stepAt N β a) = a^2 * heat N k β := by
  rw [speed,stepAt,heat,mul_pow,div_pow,Real.sq_sqrt (Vpos _).le]
  ring

lemma rate_step (N M : Shape) (β a : ℝ) :
    √(volumeRate N M) * stepAt M β a = stepAt N β a := by
  have v := Real.sqrt_pos.mpr (Vpos M)
  rw [stepAt,stepAt,rate_id,Real.sqrt_div (Vpos M).le]
  field_simp

theorem Central.compare (u : Central lmt W k b a) (v : Central lmt U k b a) (e : 0 < a)
    (q : Family lmt W b L) (p : Family lmt U b H) :
    Tendsto (fun i => heat (U i) k (b i) - heat (W i) k (b i)) lmt (𝓝 0) := by
  unfold Central at u v
  have h := q.rate_limit p
  have s := u.chord_limit q p 1
  have r := u.real_chord q (r:=fun _ => 1) tendsto_const_nhds
  have t := v.real_chord p h.sqrt
  have g := div_pos (amount_pos p.live) (amount_pos q.live)
  have z := ((s.add (h.mul r)).sub t).div (h.mul_const (a^2)) (by positivity)
  rw [mul_zero,zero_add,sub_zero,zero_div] at z
  refine z.congr fun i => ?_
  have b' := rate_pos (W i) (U i)
  simp only [Pi.div_apply,rate_step,one_mul,one_pow,mul_one,speed_eq,
    Real.sq_sqrt b'.le]
  field_simp
  ring

theorem Central.bounded (u : Central lmt W k b a) (e : 0 < a)
    (q : Family lmt W b L) :
    ∀ᶠ i in lmt, heat (W i) k (b i) ∈ Set.Icc 0 (1 / a^2) := by
  unfold Central at u
  have y := u.real_chord q (r:=fun _ => 1) tendsto_const_nhds
  filter_upwards [u.control q,u.cost 1 one_pos,
    y.eventually (lt_mem_nhds (by norm_num : -(1:ℝ)/2 < 0))] with i v r t
  have g := nonneg v
  rw [speed_eq] at g
  rw [speed_eq] at t
  refine ⟨nonneg_of_mul_nonneg_right g (pow_pos e 2),(le_div_iff₀ (pow_pos e 2)).mpr ?_⟩
  linarith only [r,t]

#print axioms speed_eq
#print axioms rate_step
#print axioms Central.compare
#print axioms Central.bounded
end Bell
end Physical
end YMCS.Marked.FiniteLevel.Flow
