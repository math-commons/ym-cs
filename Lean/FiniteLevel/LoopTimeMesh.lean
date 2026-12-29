import LoopTimeIncrementBound
/-!
# Physical spacing alone supplies the pressure regime on a growing time interval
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

open Vacuum.Forest LocalDet Near
open scoped NNReal

def Spacing (G : Grid I) (f : Filter I) :=
  ∃ c C : ℝ, 0 < c ∧ ∀ᶠ j in f, c ≤ G.mesh j * G.beta j ∧ G.mesh j * G.beta j ≤ C

lemma equal_spacing (p : ∀ᶠ j in f, G.mesh j * G.beta j = 4) : G.Spacing f :=
  ⟨4,4,by norm_num,p.mono fun _ e => ⟨e.ge,e.le⟩⟩

lemma time_volume (N : Shape) : ((N 2).val:ℝ) ≤ BulkFree.volume N := by
  have u : Function.Injective (fun t : Stamp N => (Plane.join 0 t : Site N)) := by
    intro s t e
    exact congrFun e 2
  have h := Fintype.card_le_of_injective _ u
  rw [ZMod.card] at h
  unfold BulkFree.volume
  exact_mod_cast h

lemma Grows.regime (a : G.Grows f) (p : G.Spacing f) :
    ∀ᶠ j in f, 4 ≤ G.beta j ∧ Real.log (G.beta j) ≤ BulkFree.volume (G.box j) := by
  obtain ⟨c,C,u,h⟩ := p
  filter_upwards [h,a.pos,a.fine.eventually_lt_const (show 0 < c/4 by positivity),
    a.long.eventually (eventually_ge_atTop C)] with j e v b k
  have w : 4 ≤ G.beta j := (mul_le_mul_iff_right₀ v).mp
    (le_trans (by linarith only [b] : G.mesh j * 4 ≤ c) e.1)
  have z : G.beta j ≤ ((G.box j 2).val:ℝ) := (mul_le_mul_iff_right₀ v).mp (e.2.trans k)
  exact ⟨w,(Real.log_le_self (by linarith only [w] : 0 ≤ G.beta j)).trans
    (z.trans (time_volume _))⟩

def Short (G : Grid I) (f : Filter I) (i : ℕ) :=
  ∃ L : ℕ, 0 < L ∧ ∃ᶠ j in f, (G.loops j i).word.length ≤ L

lemma Grows.short_steps (a : G.Grows f) (p : G.Spacing f) {i : ℕ} (q : G.Short f i)
    (l : ℕ) (s : ℝ≥0) (x : History) : ∃ D : ℝ, G.StepBound f l i s x D := by
  obtain ⟨L,u,e⟩ := q
  obtain ⟨D,b⟩ := prices (show (0:ℝ)<1 by norm_num)
  have h := a.regime p
  obtain ⟨c,C,v,g⟩ := p
  let K := Ribbon.constant l D L
  have t : 0 ≤ K := by
    have z := zero_le_one.trans (Ribbon.base_one (Mirror.fee_nn b l) L)
    unfold K Ribbon.constant
    positivity
  refine ⟨K/c,?_⟩
  refine (e.and_eventually ((h.and g).and a.even)).mono ?_
  rintro j ⟨d,⟨⟨w,y⟩,z,_⟩,r⟩
  have m := Ribbon.step r w b y l (G.loops j) i (G.waiting s x j) u d
  refine ((Complex.re_le_norm _).trans m).trans ?_
  have pos : 0 < G.beta j := by linarith only [w]
  change K/G.beta j ≤ _
  rw [div_mul_eq_mul_div,div_le_div_iff₀ pos v,mul_assoc]
  exact mul_le_mul_of_nonneg_left z t

end Grid

#print axioms Grid.equal_spacing
#print axioms Grid.time_volume
#print axioms Grid.Grows.regime
#print axioms Grid.Grows.short_steps

end YMCS.Torus.WilsonLoop.Time
