import CloverResponseWilson
/-! A concrete no-common-plaquette test for separating two regions. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate
namespace YMCS.Marked.Replicas
open Torus Torus.Rigid Cyclic
open Stencil
variable {N M : Shape} {β a g R : ℝ} {k : ℤ} {n : ℕ}

variable {f h : Field N → ℂ} {L : Period} {t u v : ℝ}
open scoped Classical
variable {S T : Set (Site N)} {D : Field N → ℂ}

def clear (S : Set (Site N)) (x : Site N) (i j : Axis) :=
  x ∉ S ∧ step x i ∉ S ∧ step x j ∉ S

def Isolated (S T : Set (Site N)) :=
  ∀ (x : Site N) (i j : Axis), clear S x i j ∨ clear T x i j

lemma off_face {x : Site N} {i j : Axis} (a : clear S x i j) (U V : Field N) :
    face (refresh S U V) x i j = face U x i j := by
  simp only [face,refresh,if_neg a.1,if_neg a.2.1,if_neg a.2.2]

lemma swap_refresh (a : Isolated S T) (U V W : Field N) :
    refresh S (refresh T U W) V = refresh T (refresh S U V) W := by
  funext e
  by_cases b : e.1 ∈ S
  · have g : e.1 ∉ T := ((a e.1 0 1).resolve_left fun t => t.1 b).1
    simp only [refresh,if_pos b,if_neg g]
  simp only [refresh,if_neg b]

lemma energy_split (a : Isolated S T) (U V W : Field N) :
    energy (refresh S (refresh T U W) V) + energy U =
      energy (refresh S U V) + energy (refresh T U W) := by
  unfold energy
  rw [← sum_add_distrib,← sum_add_distrib]
  refine sum_congr rfl fun x _ => ?_
  rw [← sum_add_distrib,← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rcases a x (i+1) (i+2) with b|b
  · rw [off_face b,off_face b,add_comm]
  rw [swap_refresh a,off_face b,off_face b]

theorem weight_split (a : Isolated S T) (β : ℝ) (U V W : Field N) :
    density β 0 (refresh S (refresh T U W) V) * density β 0 U =
      density β 0 (refresh S U V) * density β 0 (refresh T U W) := by
  simp only [zero_density,← Complex.ofReal_mul,Torus.gauge,← Real.exp_add,
    ← neg_add,← mul_add,energy_split a]

end YMCS.Marked.Replicas
end
