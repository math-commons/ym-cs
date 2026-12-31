import JetPinRow
/-!
# The kernels measured by the second-order and fourth-order selections
-/
set_option autoImplicit false
noncomputable section
open Finset MeasureTheory
open scoped Classical ComplexConjugate
namespace YMCS.Curvature.Jet.Sparse
open Vertices CountableRows Torus Torus.Vacuum
variable {ι α : Type}

variable (V : Input ι α Colour.Triple ℂ) (P : Parameters) (v : α → ℂ)

variable [LinearOrder ι] (hv : ∀ a, ‖v a‖ ≤ 1) (row : Row V P)

def evenDefect (X : ι → Colour.Triple) :=
  (bulk V P v X + bulk V P v (-X))/2 - low V P v X 2

omit [LinearOrder ι] in
lemma second_chunk (X : ι → Colour.Triple) :
    chunk V P v (fun a => V.p a = 2 ∧ V.d a = 2) X = second V P v X := by
  funext a
  rw [chunk,second]
  split
  · rename_i h
    simp only [letter,Input.term,Pi.neg_apply,Input.clip_neg,V.odd,prod_neg,card_univ,
      Fintype.card_fin,h.2,Complex.real_smul,Complex.ofReal_mul,Complex.ofReal_pow,
      Complex.ofReal_neg,Complex.ofReal_one]
    ring
  rfl

include hv row

theorem second_sum (i j : Pin ι) :
    HasSum (contrast V P v (fun a => V.p a = 2 ∧ V.d a = 2) i j 1)
      (quadratic V P v (probeAt i j 1) - quadratic V P v (probeAt i j (-1))) := by
  have e : contrast V P v (fun a => V.p a = 2 ∧ V.d a = 2) i j 1 =
      (fun a => second V P v (probeAt i j 1) a - second V P v (probeAt i j (-1)) a) := by
    funext a
    simp only [contrast,second_chunk,one_smul]
  rw [e]
  exact (probe_sum V P v hv row i j (by norm_num : |(1:ℝ)| ≤ 1)).sub
    (probe_sum V P v hv row i j (by norm_num : |(-1:ℝ)| ≤ 1))

lemma defect_sum {X : ι → Colour.Triple} {S : Finset ι} (h : pulse S X) :
    HasSum (chunk V P v (fun a => 4 ≤ V.p a) X) (evenDefect V P v X) := by
  have hn := pulse.neg X h
  have e : evenDefect V P v X = (rest V P v X 4 + rest V P v (-X) 4)/2 := by
    rw [evenDefect,expand V P v X h hv row,expand V P v (-X) hn hv row,
      reflect,reflect,reflect]
    ring
  have a := (((absolute V P v X h hv row 4).1.hasSum.add
    (absolute V P v (-X) hn hv row 4).1.hasSum).div_const 2)
  rw [e]
  have p : chunk V P v (fun a => 4 ≤ V.p a) X =
      (fun a => ((if 4 ≤ V.p a then letter V P v X a else 0) +
        (if 4 ≤ V.p a then letter V P v (-X) a else 0))/2) := by
    funext a
    rw [chunk]
    split <;> simp
  rw [p]
  exact a

theorem fourth_sum (i j : Pin ι) {r : ℝ} (h : |r| ≤ 1) :
    HasSum (contrast V P v (fun a => 4 ≤ V.p a) i j r)
      (evenDefect V P v (r • probeAt i j 1) - evenDefect V P v (r • probeAt i j (-1))) :=
  (defect_sum V P v hv row (small_pulse _ (probe_pulse i j (by norm_num : |(1:ℝ)| ≤ 1)) h)).sub
    (defect_sum V P v hv row (small_pulse _ (probe_pulse i j (by norm_num : |(-1:ℝ)| ≤ 1)) h))

#print axioms second_sum
#print axioms fourth_sum
end YMCS.Curvature.Jet.Sparse
end
