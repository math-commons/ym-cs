import SignedFiveAllOutputs
/-! Exact identification with the original hard exterior on the coarse lattice. -/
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

variable {R E A B : Finset (Site N)}

variable {M : Shape} {o : ℕ+} {τ ρ : ℝ}
variable {X : Site M → Site N} {D H : Finset (Site M)} {B₀ : Site M → Probe}

variable {Y : Site M → Comparison.Test M} {W : Field M} {z : Site M}
open Torus.Vacuum.Colour

variable {A : Fin n → Field (Cells.fine o M) → ℂ} {z₀ : Fin n → Site (Cells.fine o M)}

def outerTests (M : Shape) (t : ℝ) := examine (allSignals M t)

lemma outer_at (U : Field M) (x : Site M) (t : ℝ) :
    (outerTests M t x).w U =
      if x ∈ violations t U then 1 else 0 := by
  split
  next z =>
    obtain ⟨i,h⟩ := (mem_violations U x).mp z
    exact local_failure x i U h
  next z =>
    rw [mem_violations] at z
    push Not at z
    apply (face_seen (slide x U) t).mpr
    intro j
    rw [face_slide,show addr x 0 = x from zero_add x]
    exact z _

lemma outer_facial (M : Shape) (t : ℝ) (x : Site M) : Facial x (outerTests M t x) := by
  intro U V a b
  have q (i j : Axis) : Torus.face U x i j = Torus.face V x i j := by
    simp only [Torus.face,a,b]
  simp only [outer_at,mem_violations,q]

lemma outer_forces (M : Shape) (t : ℝ) (x : Site M) : Forces x t (outerTests M t x) := by
  intro U h
  have y := (mem_violations U x).mp (by
    by_contra b
    exact h (by rw [outer_at,if_neg b]))
  obtain ⟨i,v⟩ := y
  exact ⟨_,_,v⟩

lemma pass_exterior (M : Shape) (b : 0 ≤ t) (V : Field M) :
    ((pass (outerTests M t) univ).rest).w V = (Forest.exterior M t).w V := by
  have e := at_all_faces V b
  have f : (pass (examine (allSignals M t)) univ).w V = if flat t V then 1 else 0 := by
    simpa only [gate,hit,prod_empty,one_mul] using e
  by_cases z : flat t V <;>
    simp [outerTests,Comparison.Test.rest,f,Forest.exterior,Comparison.Test.sure,
      Comparison.Test.restrict,z]

end YMCS.Marked.Shell.LocalPhase
end
