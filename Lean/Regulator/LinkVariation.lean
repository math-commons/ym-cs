import Mathlib.Analysis.Calculus.Deriv.Inv
import CompactPaths
import TreeQuotient
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Complex.RealDeriv
open Matrix Filter YMCS.LatticePaths
open scoped Topology
noncomputable section
namespace YMCS.Torus.Prediction

/-! First variation at identity of the actual SU(2) transports and
the normalized mean with straight fallback, in unscaled angles. -/

def Jet (m : ℝ → Block) (v : Block) :=
  m 0 = 1 ∧ ∀ i j, HasDerivAt (fun t => m t i j) (v i j) 0

lemma prod {m n : ℝ → Block} {v w : Block} (h : Jet m v) (k : Jet n w) :
    Jet (fun t => m t * n t) (v+w) := by
  refine ⟨by simp [h.1,k.1],fun i j => ?_⟩
  have e := HasDerivAt.fun_sum (u := Finset.univ) (fun a _ => (h.2 i a).fun_mul (k.2 a j))
  simpa only [h.1,k.1,Finset.sum_add_distrib,← mul_apply,mul_one,one_mul,Matrix.add_apply] using e

lemma det {m : ℝ → Block} {v : Block} (h : Jet m v) :
    HasDerivAt (fun t => (m t).det) v.trace 0 := by
  have e := ((h.2 0 0).fun_mul (h.2 1 1)).fun_sub ((h.2 0 1).fun_mul (h.2 1 0))
  simpa [det_fin_two,trace_fin_two,h.1] using e

lemma traceless {g : ℝ → SU} {v : Block} (h : Jet (fun t => (g t).val) v) :
    v.trace = 0 := by
  have e := det h
  have t (x : ℝ) : (g x).val.det = 1 := (mem_specialUnitaryGroup_iff.mp (g x).property).2
  simp only [t] at e
  exact e.unique (hasDerivAt_const _ _)

lemma inverse {g : ℝ → SU} {v : Block} (h : Jet (fun t => (g t).val) v) :
    Jet (fun t => ((g t)⁻¹).val) (-v) := by
  have hg : g 0 = 1 := Subtype.ext h.1
  have tr := traceless h
  rw [trace_fin_two] at tr
  refine ⟨by simp only [hg,inv_one]; rfl,fun i j => ?_⟩
  simp only [inv_adjugate,adjugate_fin_two,Matrix.neg_apply]
  fin_cases i <;> fin_cases j
  · change HasDerivAt (fun t => (g t).val 1 1) (-v 0 0) 0
    rw [← eq_neg_of_add_eq_zero_right tr]
    exact h.2 1 1
  · exact (h.2 0 1).neg
  · exact (h.2 1 0).neg
  · change HasDerivAt (fun t => (g t).val 0 0) (-v 1 1) 0
    rw [← eq_neg_of_add_eq_zero_left tr]
    exact h.2 0 0

variable {N : Shape}
def d (N : Shape) (i : Axis) : Site N := Pi.single i 1
def component (v : Site N × Axis → Block) (i j : Color) :=
  fun x a => v (x,a) i j

def linear (v : Site N × Axis → Block) (x : Site N) (p : List Dir) : Block :=
  Matrix.of fun i j => TreeQuotient.path (d N) (component v i j) x p

theorem transport {U : ℝ → Field N} {v : Site N × Axis → Block}
    (h : ∀ x, Jet (fun t => (U t x).val) (v x)) (x : Site N) (p : List Dir) :
    Jet (fun t => ((links (U t)).along x p).val) (linear v x p) := by
  induction p generalizing x with
  | nil =>
    refine ⟨rfl,fun i j => ?_⟩
    exact hasDerivAt_const _ _
  | cons a p ih =>
    rcases a with ⟨a,s⟩
    cases s
    · exact prod (h (x,a)) (ih (x+d N a))
    · exact prod (inverse (h (x-d N a,a))) (ih (x+ -d N a))

def size (m : Block) := Real.sqrt m.det.re

def choose (m fallback : Block) : Block :=
  if 1/2 ≤ size m then ((size m:ℂ)⁻¹) • m else fallback

theorem normalize {m : ℝ → Block} {v : Block} (h : Jet m v) (tr : v.trace = 0)
    (fallback : ℝ → Block) : Jet (fun t => choose (m t) (fallback t)) v := by
  have e := det h
  rw [tr] at e
  have r : HasDerivAt (fun t => (m t).det.re) 0 0 :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 e
  have b : HasDerivAt (fun t => size (m t)) 0 0 := by
    simpa only [size,zero_div] using r.sqrt (by simp [h.1])
  have hp : size (m 0) = 1 := by simp [size,h.1]
  have good : ∀ᶠ t in 𝓝 (0 : ℝ), 1/2 < size (m t) :=
    b.continuousAt.eventually (lt_mem_nhds (by norm_num [hp]))
  refine ⟨?_,fun i j => ?_⟩
  · norm_num [choose,size,h.1]
  have a := (b.inv (by simp [hp])).ofReal_comp.fun_mul (h.2 i j)
  simp [hp] at a
  apply a.congr_of_eventuallyEq
  filter_upwards [good] with t ht
  simp only [choose,if_pos ht.le,Matrix.smul_apply,smul_eq_mul]

variable {J : Type*} [Fintype J]
def avg (w : J → ℂ) (m : J → Block) : Block :=
  Matrix.of fun i j => ∑ r, w r * m r i j

lemma average (w : J → ℂ) (hs : ∑ r, w r = 1) (m : ℝ → J → Block) (v : J → Block)
    (h : ∀ r, Jet (fun t => m t r) (v r)) :
    Jet (fun t => avg w (m t)) (avg w v) := by
  constructor
  · ext i j
    simp only [avg,of_apply,fun r => (h r).1,← Finset.sum_mul,hs,one_mul]
  intro i j
  exact HasDerivAt.fun_sum (u := Finset.univ) fun r _ => ((h r).2 i j).const_mul (w r)

lemma avg_trace (w : J → ℂ) (v : J → Block) (h : ∀ r, (v r).trace = 0) :
    (avg w v).trace = 0 := by
  rw [trace_fin_two]
  simp only [avg,of_apply,← Finset.sum_add_distrib,← mul_add,← trace_fin_two,h,mul_zero,
    Finset.sum_const_zero]

def prediction (U : Field N) (x : Site N) (w : J → ℂ)
    (p : J → List Dir) (fallback : List Dir) : Block :=
  choose (avg w (fun r => ((links U).along x (p r)).val))
    ((links U).along x fallback).val

theorem derivative {U : ℝ → Field N} {v : Site N × Axis → Block}
    (h : ∀ x, Jet (fun t => (U t x).val) (v x))
    (x : Site N) (w : J → ℂ) (hs : ∑ r, w r = 1)
    (p : J → List Dir) (fallback : List Dir) :
    Jet (fun t => prediction (U t) x w p fallback)
      (avg w (fun r => linear v x (p r))) := by
  have e (r : J) := transport h x (p r)
  exact normalize (average w hs (fun t r => ((links (U t)).along x (p r)).val)
    _ e) (avg_trace _ _ (fun r => traceless (e r))) _

variable {Y : Type*} [AddCommGroup Y]

/-- Unscaled derivative of a coarse link with the prescribed walks,
including both endpoint legs. It is the full predictor of TreeQuotient. -/
theorem tree_derivative {U : ℝ → Field N} {v : Site N × Axis → Block}
    (h : ∀ x, Jet (fun t => (U t x).val) (v x))
    (G : TreeQuotient.Grid (Site N) Y Axis J) (hd : G.d = d N)
    (y : Y) (a : Axis) (i j : Color) :
    HasDerivAt (fun t => prediction (U t) (G.corner y) G.w
        (fun r => G.walks r ++ (TreeQuotient.segment a G.l ++ TreeQuotient.rev (G.walks r)))
        (TreeQuotient.segment a G.l) i j)
      (G.full (component v i j) y a) 0 := by
  unfold TreeQuotient.Grid.full
  rw [hd]
  exact (derivative h (G.corner y) G.w G.sum
    (fun r => G.walks r ++ (TreeQuotient.segment a G.l ++ TreeQuotient.rev (G.walks r)))
    (TreeQuotient.segment a G.l)).2 i j

end YMCS.Torus.Prediction
end
