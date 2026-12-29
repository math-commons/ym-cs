import SignedFiveClockRead
/-! The same site tests feed both the original signed expectation and the last positive comparison. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.Shell.LocalPhase
open Torus Torus.Rigid Cyclic Stencil Replicas
open Torus.Bridge.Chart Torus.Vacuum Torus.Vacuum.Comparison
open Unpaired LinkRP
variable {N : Shape} {β : ℝ} {k : ℤ} {L : Period}
variable {r m : ℕ} {F G : Field N → ℂ}


open Torus.Bridge
variable {ι : Type}  {w s d y a b n j : ℕ}
variable {x : ι → Index} {u : ι → Probe} {q : Mesh 1}

variable {f : Probe} {t c l : ℝ} {i : ℕ}

variable {S : Finset (Site N)} {u₁ : Site N → Probe}

open MarkFlow
variable {δ : ℝ}

def examine (u : Site N → Probe) (x : Site N) : Comparison.Test N where
  w U := (u x).f (input (slide x U))
  meas := (query N (u x)).meas.comp (slide_law x).measurable
  lo _ := (u x).pos _
  hi _ := (u x).hi _

def siteLine (S : Finset (Site N)) (u : Site N → Probe) :=
  line S (clockIndex 0) u

lemma zero_clock (x : Site N) : locate N (clockIndex 0 x) = x := by
  rw [clock_site x (Nat.zero_le _)]
  have e : clockShift N 0 = 0 := by funext d; simp [clockShift]
  rw [e,add_zero]

lemma hit_line (S : Finset (Site N)) (u : Site N → Probe) (U : Field N) :
    (hit (examine u) S).w U = (siteLine S u).f (input U) := by
  refine prod_congr rfl fun x _ => ?_
  change (u x).f (input (slide x U)) = (u x).f (Unpaired.travel (clockIndex 0 x) (input U))
  rw [travel_field,zero_clock]

def manyAt (q : Mesh 1) (k : ℤ) (u : Site q.sides → Probe) :=
  sieveLaw (density (beta 1 q.a) k) (Z q.sides (beta 1 q.a) k) (examine u)

lemma reading_free (q : Mesh 1) (k : ℤ) (u : Site q.sides → Probe) (A : Finset (Site q.sides)) :
    ‖manyAt q k u A ∅‖ = readout (beta 1 q.a) k q.sides (siteLine A u) := by
  have g (U : Field q.sides) : (gate (examine u) A ∅).w U = (siteLine A u).f (input U) := by
    rw [gate,← hit_line]
    simp only [pass,hit,prod_empty,mul_one]
  simp only [manyAt,sieveLaw,tally,g,Complex.real_smul,readout,Torus.expectation]
  simp only [mul_comm]

lemma reading_start (q : Mesh 1) (k : ℤ) (u : Site q.sides → Probe) :
    manyAt q k u ∅ ∅ = 1 := by
  simp only [manyAt,sieveLaw,tally,gate,pass,hit,prod_empty,mul_one,one_smul]
  exact div_self (grid_nz k q)

end YMCS.Marked.Shell.LocalPhase
end
