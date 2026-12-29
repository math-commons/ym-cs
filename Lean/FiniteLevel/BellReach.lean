import BellMeasure
/-!
# Simultaneous control at every point of a large compact coupling set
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

lemma Contact.window_bound (p : Contact N k β D w c x)
    (u : Band N β) (v : Prices 1 D) (t : 0 < w) (f : 0 < R)
    (e : 2*R*knob k D w / √(V N) ≤ w/4) :
    Bell.chord N k (β*x) (R*stepAt N (β*x) (knob k D w)) ≤ R^2/4 := by
  let y := x*R*knob k D w / √(V N)
  have j := knob_pos k D t
  have d := Vpos N
  have b := zero_lt_one.trans_le p.index.1
  have m : |y| ≤ w/4 := by
    unfold y
    rw [abs_of_pos (by positivity)]
    exact le_trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right p.index.2 f.le) j.le)
      (Real.sqrt_nonneg _)) e
  rw [show R*stepAt N (β*x) (knob k D w) = β*y by unfold stepAt y;ring]
  refine (p.chord u v t m).trans ?_
  unfold y
  rw [div_pow,mul_pow,knob_sq k D t,Real.sq_sqrt d.le]
  have l := tax_pos k D t
  field_simp
  linarith only [pow_le_pow_left₀ b.le p.index.2 2]

lemma central_at_contact {r : I → ℝ} (q : Family lmt W (fun i => b i*r i) L)
    (p : Prices 1 D) (e : 0 < w) (h : ∀ᶠ i in lmt, Band (W i) (b i))
    (j : ∀ᶠ i in lmt, r i ∈ goodSet (W i) k (b i) D w) :
    Central lmt W k (fun i => b i * r i) (knob k D w) := by
  refine ⟨q.good.mono (fun i m => (step_pos _ m.2.pos (knob_pos _ _ e)).le),step_ratio q _,?_⟩
  intro x u
  have y := (Real.tendsto_sqrt_atTop.comp q.large).const_div_atTop (2*x*knob k D w)
  filter_upwards [h,j,y.eventually (ge_mem_nhds (show 0 < w/4 by positivity))] with i a v r'
  obtain ⟨c,l⟩ := v
  exact l.window_bound a p e u r'

theorem simultaneous {r : I → ℝ} (q : Family lmt W b L) (p : Prices 1 D) (e : 0 < w)
    (j : ∀ᶠ i in lmt, r i ∈ goodSet (W i) k (b i) D w)
    (v : Family lmt U (fun i => b i*r i) H) :
    Central lmt U k (fun i => b i*r i) (knob k D w/3) := by
  refine ⟨v.good.mono (fun i m => (step_pos _ m.2.pos (div_pos (knob_pos k D e)
    (by norm_num : (0:ℝ)<3))).le),step_ratio v _,?_⟩
  intro x y
  apply mem_iff_ultrafilter.mpr
  intro f d
  have z := j.filter_mono d
  obtain ⟨u,l,t⟩ := settled (w:=1) (g:=r) f (by
    rw [show (1:ℝ)+1 = 2 by norm_num]
    exact z.mono fun i m => good_subset _ _ _ _ _ m)
  have a := family_resize (refine_family q d) t (zero_lt_one.trans_le l.1)
  have b' := central_at_contact a p e ((band_limit q).filter_mono d) z
  exact (b'.transfer (knob_pos _ _ e) a (refine_family v d)).cost x y

#print axioms Contact.window_bound
#print axioms central_at_contact
#print axioms simultaneous
end Bell
end Physical
end YMCS.Marked.FiniteLevel.Flow
