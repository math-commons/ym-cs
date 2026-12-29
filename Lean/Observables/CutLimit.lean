import CutPower
import CutThree

/-!
# Calibrated panel purity at one fixed physical time
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical InnerProductSpace ComplexConjugate
namespace YMCS.Five.Exterior.Slab.Integrated
open Torus Torus.ShortTrace

open Torus.ObservationGrid Strip.Cutoff LimitRank
open YMCS.Marked
variable {α w : ℕ → ℝ} {g R x y c : ℝ} {k : ℤ} {l r : ℕ} {P : Period → ℝ}
  {X : ℕ → ℝ} {T : Tower α w g k R x y}

def atUnit (T : Tower α w g k R x y) (i : ℕ) :=
  (T.panel i).T ^ ticksAt α R 1 i

lemma panel_ratio (T : Tower α w g k R x y) (j : ∀ i, 0 < α i) (q : 0 < R) (i : ℕ) :
    operatorPurity (atUnit T i) =
      Strip.Cutoff.traceAt (T.list i) (reading α R 1 i + reading α R 1 i) /
      Strip.Cutoff.traceAt (T.list i) (reading α R 1 i)^2 :=
  cut_price (T.panel i) (div_pos (j i) q) (positive_ticks α R 1 i) _

theorem panel_limit (T : Tower α w g k R x y) (a : Profile α w g k P)
    (j : ∀ i, 0 < α i) (e : Tendsto α atTop (𝓝[>] 0)) (q : 0 < R)
    (s : 0 < x) (t : 0 < y) (h : HeatList (fun z => box P R z x y) X) :
    Tendsto (fun i => operatorPurity (atUnit T i)) atTop (𝓝 (purity (box P R) x y)) := by
  have data := T.data a j e q s t
  have u := reading_limit j e q (t:=1) one_pos
  have u₂ := u.add u
  rw [one_add_one_eq_two] at u₂
  have d := (data.trace h one_pos u).2
  have v := (data.trace h (by norm_num : (0:ℝ) < 2) u₂).2
  rw [purity,exp_sub,two_mul,exp_add,← sq]
  exact (v.div (d.pow 2) (by positivity)).congr fun i => (panel_ratio T j q i).symm

def OnShape (α w : ℕ → ℝ) (g : ℝ) (k : ℤ) (R x y c : ℝ) :=
  ∃ T : Tower α w g k R x y, ∃ᶠ i in atTop, CutTest (atUnit T i) c

theorem OnShape.lower (d : OnShape α w g k R x y c) (a : Profile α w g k P)
    (j : ∀ i, 0 < α i) (e : Tendsto α atTop (𝓝[>] 0)) (q : 0 < R)
    (s : 0 < x) (t : 0 < y) (u : Trace (box P R)) :
    1-c ≤ purity (box P R) x y := by
  obtain ⟨H,b⟩ := d
  exact ge_of_tendsto_of_frequently (panel_limit H a j e q s t (u.lists s t).choose_spec)
    (b.mono fun _ v => v.lower)

#print axioms panel_ratio
#print axioms panel_limit
#print axioms OnShape.lower

end YMCS.Five.Exterior.Slab.Integrated
