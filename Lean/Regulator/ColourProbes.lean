import TwoSpikes
import LongResponse
import BareReach

open Matrix Filter Topology Finset
open scoped ContDiff ComplexConjugate Classical
namespace YMCS.Torus.Vacuum.Slice
open Cells Schur.Estimate LatticePaths Prediction Germ Stationary
noncomputable section
variable {l : ℕ+} {M : Shape}

open YMCS.Ward.Path YMCS.HighForm.Series
namespace ResponseKernel
open Schur.Window
variable {β τ : ℝ} {A : Field (fine l M) → ℝ} {C : Schur.Cov (fine l M)}
    (old : Solved τ (fine l M) β C A)
    (W : Form (bare l M τ (normalizedAction β A) 1 1))

def probe (i : Free l M) (a : Colour.Triple) : Space2 l M := PiLp.single 2 i a

lemma fill_probe (i : Free l M) (a : Colour.Triple) (e : Edge l M) (c : Axis) :
    fill (probe i a) e c = if e = i.val then a c else 0 := by
  by_cases h : e = i.val
  · subst e
    simp [fill,i.property,probe]
  rw [fill,if_neg h]
  split
  · rfl
  · rename_i p
    have b : (⟨e,p⟩ : Free l M) ≠ i := fun t => h (congrArg Subtype.val t)
    rw [probe,PiLp.single_apply,if_neg b]
    rfl

lemma colour_probe (i : Free l M) (a : Colour.Triple) (c : Axis) :
    Vacuum.components (vel (fill (probe i a))) c = spike i.val.1 i.val.2 (a c) := by
  funext x d
  rw [Vacuum.components,vel,color_algebra,fill_probe,spike]
  rcases i with ⟨⟨y,k⟩,e⟩
  by_cases t : x = y <;> simp [t,apply_ite Complex.ofReal]

lemma colour_add (x y : Space2 l M) (c : Axis) :
    Vacuum.components (vel (fill (x+y))) c =
      Vacuum.components (vel (fill x)) c + Vacuum.components (vel (fill y)) c := by
  funext z i
  simp only [Vacuum.components,vel,color_algebra,Pi.add_apply,← Complex.ofReal_add]
  rw [fill,fill,fill]
  split <;> simp

def incoming (β : ℝ) (C : Schur.Cov (fine l M)) (v : Space2 l M) :=
  form β C (vel (fill v))

def tint (a b : Colour.Triple) (t : ℂ) := ∑ i, ((b i:ℂ) * conj (a i:ℂ) * t).re

theorem incoming_mixed (hc : Schur.Positive C) (hb : 0 < β) (i j : Free l M)
    (a b : Colour.Triple) :
    incoming β C (probe i a + probe j b) - incoming β C (probe i a) -
      incoming β C (probe j b) =
    2 * β * tint a b (Schur.Window.kernel C (j.val.1-i.val.1) i.val.2 j.val.2) := by
  unfold incoming form tint
  rw [← sum_sub_distrib,← sum_sub_distrib,mul_sum]
  refine sum_congr rfl (fun k _ => ?_)
  rw [colour_add,colour_probe,colour_probe]
  exact single_value hc hb _ _ _ _ _ _

end ResponseKernel
end
end YMCS.Torus.Vacuum.Slice
