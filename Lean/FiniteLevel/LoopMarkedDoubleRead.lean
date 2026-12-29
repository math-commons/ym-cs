import LoopMarkedTwoRates

/-!
# Exact logged mass with both rates and one deletion
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Torus.WilsonLoop.Marked
open YMCS.Vertices YMCS.CountableRows YMCS.Torus.Vacuum
open YMCS.Marked.Rows

open YMCS.AbsoluteSeries YMCS.SpatialCost YMCS.Occurrence
variable {ι α β γ : Type} [LinearOrder ι]
    (V : Input ι α Colour.Triple ℂ) (W : Input ι β Colour.Triple ℂ)
    (U : Input ι γ Colour.Triple ℂ) (P : Parameters)
variable {J Y : Type} [PseudoMetricSpace Y] {p : ι → Y} {q : J → Y} {σ : ℝ}
variable {V W U}
variable (A : Ribbon V p q σ) (B : Ribbon W p q σ) (C : Ribbon U p q σ)
variable [Fintype ι] [Countable α] [Countable β] [Countable γ]
    (s : Spare P) (rv : Row V P) (rw : Distributed W P) (ru : Target U P)


variable (R : β → Prop) (S : γ → Prop) (y k u : ℂ)
    (hy : ‖y‖ ≤ 1) (hk : ‖k‖ ≤ 1) (hu : ‖u‖ ≤ 1)

def twoLog [LinearOrder (ι ⊕ Fin 1)] :=
  gapLog (augmented V W U) (twice P s) (right 0)
    (sum3 A.low B.low C.low) (double A B C R S y k u)

def ground (x : J → ℂ) := free V W P (A.eval x) (gate R y (B.eval x))

def payload (x : J → ℂ) := source U P (fork S k u (C.eval x))

omit [LinearOrder ι] [Fintype ι] [Countable γ] in
lemma empty_payload (x : J → ℂ) : payload P C S 0 0 x = 0 := by
  funext X
  simp [payload,source,fork]

include rv rw ru s hy
theorem double_read [LinearOrder (ι ⊕ Fin 1)] (hk : ‖k‖ ≤ 1) (hu : ‖u‖ ≤ 1)
    (hσ : 0 ≤ σ) (x : J → ℂ) (hx : ∀ j, ‖x j‖ ≤ 1) :
    LogRead (P.δ/P.t) (ground P A B R y x) (payload P C S k u x) 1
      (twoLog P A B C s R S y k u x) := by
  have a := A.bound hσ x hx
  have b (i : β) := (gate_bound R y (B.eval x) hy i).trans (B.bound hσ x hx i)
  have c (i : γ) := (fork_bound S k u (C.eval x) i hk hu).trans (C.bound hσ x hx i)
  have m := deleting V W U P s _ _ _ rv rw ru a b c 1
  have p := augmented_row V W U P s rv rw ru
  have hz := mix_disk _ _ (fun i => (1:ℂ) * fork S k u (C.eval x) i) a b
    (fun i => by rw [one_mul]; exact c i)
  have r := (coefficients (augmented V W U) (twice P s) volume Slice.triple_dim
    p (still_open P s) (mem_univ (right 0))).2.2
      (multiplyTarget (A.eval x) (gate R y (B.eval x)) (fork S k u (C.eval x)) 1) hz
  have hi := m.1
  have lo := m.2
  unfold missing at lo
  rw [hi,lo] at r
  refine ⟨r.2.1,r.1,?_⟩
  rw [twoLog,gapLog,double_eval,hi,lo]
  rfl

theorem empty_log [LinearOrder (ι ⊕ Fin 1)] (hσ : 0 ≤ σ)
    (x : J → ℂ) (hx : ∀ j, ‖x j‖ ≤ 1) :
    twoLog P A B C s R S y 0 0 x = 0 := by
  have r := double_read P A B C s rv rw ru R S y 0 0 hy (by simp) (by simp) hσ x hx
  have e := r.2.2
  have z (D : (ι → Colour.Triple) → ℂ) : twist D 0 1 = D := by
    funext X
    simp [twist]
  rw [empty_payload,z,div_self r.1,Complex.log_one] at e
  exact e

#print axioms empty_payload
#print axioms double_read
#print axioms empty_log
end YMCS.Torus.WilsonLoop.Marked
