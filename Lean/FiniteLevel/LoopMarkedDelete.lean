import LoopMarkedRatio

/-!
# Deleting the sole auxiliary Gaussian site exactly turns off the distinguished class
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Torus.WilsonLoop.Marked
open YMCS.Vertices YMCS.CountableRows YMCS.Torus.Vacuum
open YMCS.Marked.Rows

open YMCS.Occurrence YMCS.TagStep
open YMCS.Marked.XJ.Match.Compatible
variable {ι α β γ : Type} [LinearOrder ι]
    (V : Input ι α Colour.Triple ℂ) (W : Input ι β Colour.Triple ℂ)
    (U : Input ι γ Colour.Triple ℂ) (P : Parameters)
variable [LinearOrder (ι ⊕ Fin 1)] [Fintype ι] [Countable α] [Countable β] [Countable γ]
    (s : Spare P) (v : α → ℂ) (w : β → ℂ) (z : γ → ℂ)
    (rv : Row V P) (rw : Distributed W P) (ru : Target U P)
    (hv : ∀ a, ‖v a‖ ≤ 1) (hw : ∀ a, ‖w a‖ ≤ 1) (hz : ∀ a, ‖z a‖ ≤ 1)

def multiplyTarget (k : ℂ) := mix v w (fun a => k * z a)

def twist (A B : (ι → Colour.Triple) → ℂ) (k : ℂ) :=
  fun X => A X * Complex.exp (k * B X)

def free := fun X => Complex.exp (source V P v X) * Complex.exp (source W P w X)

def missing {χ : Type} [LinearOrder χ] [Fintype χ] (x : χ) := univ.erase x

include rv rw ru hv hw hz

omit [Countable α] [Countable β] [Countable γ] in
theorem deleting (k : ℂ) :
    let L := augmented V W U
    let Q := twice P s
    let N := multiplyTarget v w z k
    let r := P.δ/P.t
    actual L Q volume univ N =
      partition r (twist (free V W P v w) (source U P z) k) ∧
    actual L Q volume (missing (right 0)) N =
      partition r (free V W P v w) := by
  intro L Q N r
  have same : N = TagMoment.marked tag (mix v w z) (fun _ => k) := by
    funext j
    rcases j with (a|a)|a <;> rfl
  have e := TagMoment.generate L Q right tag (mix v w z)
    (augmented_row V W U P s rv rw ru) (mix_disk v w z hv hw hz) volume
    (support (join V W) U (fun _ => (0:Fin 1))) (fun _ => k)
  rw [← same] at e
  have full : active (right (ι:=ι)) {(0:Fin 1)} = univ := by
    ext i
    simp [TagStep.mem]
  have off : active (right (ι:=ι)) (∅ : Finset (Fin 1)) = missing (right 0) := by
    have d := TagStep.erase (right (ι:=ι)) ∅ (i:=(0:Fin 1)) (notMem_empty _)
    rw [show insert (0:Fin 1) ∅ = ({0}:Finset (Fin 1)) from rfl,full] at d
    exact d.symm
  have hp := div_pos (P.tp.trans_le P.td) P.tp
  have den := congrFun e ∅
  have num := congrFun e {0}
  have a := density V W U P s v w z rv rw hv hw
  have b := inserted V W U P s v w z
  simp only [TagStep.Z,TiltProduct.gen,MarkedIntegral.tilt,off,full,prod_empty,mul_one,
    prod_singleton,L,Q,a,b] at den num
  constructor
  · rw [num]
    exact mode_project hp (left (n:=1)) (twist (free V W P v w) (source U P z) k)
  · rw [den]
    exact mode_project hp (left (n:=1)) (free V W P v w)

#print axioms deleting
end YMCS.Torus.WilsonLoop.Marked
