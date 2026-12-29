import LoopTimeCollar
/-!
# Vanishing positive delays in the absence of a contact discontinuity
-/
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Filter Finset
open scoped Classical Topology ComplexConjugate
namespace YMCS.Torus.WilsonLoop.Time
open LatticePaths Vacuum
variable {N : Shape}
open Bridge YMCS.Marked.FiniteLevel.FiveBox SiteCut
open scoped ComplexOrder
open YMCS.Marked

namespace Grid
variable {I : Type} {G : Grid I} {f : Filter I} {u v w : Tape ℝ}
variable {p q : I → ℝ → ℤ} {z r : I → ℤ} {t : ℝ}
variable {l : ℕ} {S : Data}

open scoped NNReal InnerProductSpace
open UnitTime

open History

lemma collar_target {x : History}
    (c : ContinuousAt (fun s => overlap S x (later s x)) 0) {ε : ℝ} (p : 0 < ε) :
    ∃ s : ℝ≥0, 0 < s ∧
      (overlap S x x).re + max (overlap S x x).re (overlap S x (later s x)).re -
        4 * (overlap S x (later s x)).re + 2 * (overlap S x (later (s+s) x)).re < ε := by
  let C := fun s => (overlap S x (later s x)).re
  let U := fun s => (overlap S x x).re + max (overlap S x x).re (C s) -
    4 * C s + 2 * C (s+s)
  have hc : ContinuousAt C 0 := Complex.continuous_re.continuousAt.comp c
  have hd : ContinuousAt (fun s => C (s+s)) 0 :=
    (show ContinuousAt C (0+0) by simpa using hc).comp (f:=fun s => s+s) (by fun_prop)
  have e : ContinuousAt U 0 :=
    (continuousAt_const.add (continuousAt_const.max hc) |>.sub
      (continuousAt_const.mul hc)).add (continuousAt_const.mul hd)
  have d := e.continuousWithinAt (s:=Set.Ioi 0) |>.tendsto
  have k : U 0 = 0 := by simp [U,C]; ring
  rw [k] at d
  obtain ⟨n,k⟩ := ((d.comp Transfer.width_down).eventually_lt_const p).exists
  exact ⟨_,Transfer.width_pos n,k⟩

lemma twice_delay (d : G.Grows f) (h : G.At f z 0) {s : ℝ≥0} (p : 0 < s) :
    ∀ᶠ j in f, z j + z j ≤ (G.ticks j s:ℤ) := by
  have k := d.tick (NNReal.coe_pos.mpr p)
  have a := k.sub (h.add h)
  rw [add_zero,sub_zero] at a
  exact (d.positive a (NNReal.coe_pos.mpr p)).mono fun _ e => (sub_pos.mp e).le

variable {X : Film I} {x : History}

theorem Aligned.heal (w : G.Aligned f X x) (a : G.HasLimit f l S)
    (c : ContinuousAt (fun s => overlap S x (later s x)) 0)
    (h : G.At f z 0) (m : ∀ᶠ j in f, 0 ≤ z j) :
    G.Matches f l (fun j => move (z j) (X j)) X := by
  intro Z q
  rw [Metric.tendsto_nhds]
  intro ε p
  obtain ⟨s,b,e⟩ := collar_target c (sq_pos_of_pos p)
  have k := a.grows.tick (NNReal.coe_pos.mpr b)
  have v := (k.add k).sub h
  rw [sub_zero,← NNReal.coe_add] at v
  have y := w.echo_zero a
  have u := w.echo_move a b k
  have r := w.echo_move a (add_pos b b) v
  have g := (((y.add (y.max u)).sub (u.const_mul 4)).add (r.const_mul 2)).eventually_lt_const e
  filter_upwards [g,a.grows.even,a.grows.thermal,Visible.front q,m,twice_delay a.grows h b,
    Visible.through (w.visible a.grows) a.grows (NNReal.coe_pos.mpr b) k] with j j₁ j₂ j₃ j₄ j₅ j₆ j₇
  rw [dist_zero_right]
  exact lt_of_pow_lt_pow_left₀ 2 p.le ((collar l (G.loops j) j₂ j₃ j₄ j₇ j₅ j₆).trans_lt j₁)

end Grid

#print axioms Grid.collar_target
#print axioms Grid.twice_delay
#print axioms Grid.Aligned.heal

end YMCS.Torus.WilsonLoop.Time
