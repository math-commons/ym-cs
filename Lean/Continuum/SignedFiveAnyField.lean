import SignedFiveAnyFace
import SignedFiveFullSite
/-! The passing product equals the original global small-field indicator. -/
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

open Torus.Vacuum.Forest

def allSignals (N : Shape) (t : ℝ) := fun _ : Site N => anyFace t

lemma local_failure (x : Site N) (d : Axis) (U : Field N)
    (v : t < Vacuum.defect (Torus.face U x (d+1) (d+2))) :
    (examine (allSignals N t) x).w U = 1 := by
  have y : addr x 0 = x := zero_add x
  have e : (flag d t).f (input (slide x U)) = 1 := by
    simp only [flag,plate_input,face_slide,y,if_pos v]
  have a : (∏ j : Axis, (1-(flag j t).f (input (slide x U)))) = 0 :=
    prod_eq_zero (mem_univ d) (by rw [e,sub_self])
  simp only [examine,allSignals,anyFace,a,sub_zero]

lemma at_all_faces (U : Field N) (b : 0 ≤ t) :
    (gate (examine (allSignals N t)) ∅ univ).w U = if flat t U then 1 else 0 := by
  simp only [gate,pass,hit,prod_empty,one_mul,Comparison.Test.rest]
  split
  next v =>
    apply prod_eq_one
    intro x _
    have z : (examine (allSignals N t) x).w U = 0 := by
      apply (face_seen (slide x U) t).mpr
      intro d
      rw [face_slide]
      exact v _ _ _
    rw [z,sub_zero]
  next v =>
    have e := mt (flat_cyclic U b) v
    push Not at e
    obtain ⟨⟨x,d⟩,u⟩ := e
    exact prod_eq_zero (mem_univ x) (by rw [local_failure x d U u,sub_self])

end YMCS.Marked.Shell.LocalPhase
end
