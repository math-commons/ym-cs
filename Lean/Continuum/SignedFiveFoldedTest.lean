import SignedFivePlaceTests
/-! Pull a product through one core window, conditional on its noise. -/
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


open Torus.Vacuum.Forest Torus.Vacuum.Slice
open Torus.Vacuum.Colour YMCS.LatticePaths Torus.Schur.Estimate
open YMCS.TreeQuotient (segment rev)
open scoped Matrix.Norms.L2Operator
variable {M : Shape} {o : ℕ+} {v ρ t : ℝ} {R d : ℕ}
variable {x y z : Site N} {U V : Field N} {W : Field M}

variable {H : Comparison.Test N} {Y : Site N → Comparison.Test N}
variable {E : Finset (Site N)} {B : ℝ}

variable {A : Site M → Comparison.Test M} {D : Finset (Site M)}
variable {g : Comparison.Test M} {i : Site M}

def addFaces (t : ℝ) (Y : Site N → Comparison.Test N) :=
  fun x => pairTest (checkFace t x) (Y x)

lemma Mild.faces (h : Mild r t E Y) (a : 1 ≤ r) (p : t ≤ v) :
    Mild r t E (addFaces v Y) := by
  constructor
  · intro x U V g
    exact congrArg₂ (· * ·) (face_local v x a U V g) (h.loc x U V g)
  intro x g U s
  simp only [addFaces,pairTest,face_safe x a p U s,h.safe x g U s,one_mul]

lemma add_exact (Y : Site N → Comparison.Test N) (U : Field N) (t : ℝ) :
    (hit (addFaces t Y) univ).w U = (pass (outerTests N t) univ).w U * (hit Y univ).w U :=
  prod_mul_distrib

def foldAt (o : ℕ+) (W : Field M) (B : ℝ) (A : Site M → Comparison.Test M) :=
  addFaces (MarkFlow.radius B) (stationed o W (addFaces (MarkFlow.radius B) A))

lemma distance_pos (o : ℕ+) (r : ℕ) : 1 ≤ distanceIn o r := by
  unfold distanceIn reachFace reach
  omega

lemma Mild.fold (h : Mild r t D A) (a : 1 ≤ r) (o : ℕ+) (W : Field M)
    (b : 0 ≤ t) (p : t ≤ MarkFlow.radius B) :
    Mild (distanceIn o r) (portion o*t) (exposure o r W (portion o*t) D) (foldAt o W B A) :=
  (((h.faces a p).station o W b).faces (distance_pos o r)
    ((mul_le_of_le_one_left b (fraction_small _)).trans p))

open MarkFlow

lemma fold_exact (A : Site M → Comparison.Test M) (U : Field (Cells.fine o M))
    (W : Field M) (b : 0 ≤ MarkFlow.radius B) :
    (coreCut o M B).accept U (W * Vacuum.predict o M U) *
      (hit A univ).w (W * Vacuum.predict o M U) =
    if quiet W (MarkFlow.radius B) then (hit (foldAt o W B A) univ).w U else 0 := by
  rw [core_fact U W B b,foldAt,add_exact,stationed_exact,add_exact,all_pass b,all_pass b]
  split
  · rw [mul_assoc]
  rw [zero_mul]

end YMCS.Marked.Shell.LocalPhase
end
