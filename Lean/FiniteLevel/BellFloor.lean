import BellUniversal
/-!
# A uniform positive heat capacity floor at the selected couplings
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

lemma heat_ratio (u : Standard lmt W k b) (q : Family lmt W b L)
    (v : Family lmt U b H) :
    Tendsto (fun i => heat (U i) k (b i)/heat (W i) k (b i)) lmt (𝓝 1) := by
  have e := (div_pos (amount_pos v.live) (amount_pos q.live)).ne'
  have a := (u.transfer q v).2.div (q.rate_limit v) e
  rw [div_self e] at a
  refine a.congr' ?_
  filter_upwards [q.good] with i j
  have z := j.2.pos
  have p := Vpos (W i)
  have l := Vpos (U i)
  rw [Pi.div_apply,heat,heat,rate_id]
  field_simp

lemma Summit.heat (m : Summit N k β D x) :
    1/spend k D ≤ Bell.heat N k x := by
  have f := m.positive.2
  have p := m.positive.1
  have j : margin β (spanFactor k D) x ≤ x :=
    (min_le_left _ _).trans (sub_le_self _ (half_pos m.base).le)
  have a := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ p.le j 2) f.le
  have b := spend_pos m.fee k
  have v := Vpos N
  rw [Bell.heat]
  field_simp
  linarith only [m.bulk,mul_le_mul_of_nonneg_right a b.le]

theorem reach_floor {r : I → ℝ} (q : Family lmt W b L)
    (j : ∀ᶠ i in lmt, Summit (W i) k (b i) D (b i*r i))
    (v : Family lmt U (fun i => b i*r i) H) :
    ∀ᶠ i in lmt, 1/(2*spend k D) ≤ heat (U i) k (b i*r i) := by
  have a : ∀ᶠ i in lmt, r i ∈ Set.Icc (1/2) (spanFactor k D+1) := by
    filter_upwards [j] with i m
    simpa only [mul_div_cancel_left₀ _ m.base.ne'] using peak_ratio m
  have t : Tendsto (fun i => heat (U i) k (b i*r i)/heat (W i) k (b i*r i)) lmt (𝓝 1) := by
    apply (tendsto_iff_ultrafilter _ _ _).mpr
    intro f d
    obtain ⟨H',l⟩ := adjusted_family q f d a
    exact heat_ratio (standard_of_summit l (j.filter_mono d)) l (refine_family v d)
  filter_upwards [j,t.eventually (le_mem_nhds (by norm_num : (1:ℝ)/2 < 1))] with i m g
  have s := spend_pos m.fee k
  rw [le_div_iff₀ ((one_div_pos.mpr s).trans_le m.heat)] at g
  rw [show 1/(2*spend k D) = 1/2*(1/spend k D) by ring]
  exact (mul_le_mul_of_nonneg_left m.heat (by norm_num)).trans g

#print axioms heat_ratio
#print axioms Summit.heat
#print axioms reach_floor
end Bell
end Physical
end YMCS.Marked.FiniteLevel.Flow
