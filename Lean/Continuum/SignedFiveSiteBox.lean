import SignedFiveShieldStep
/-! Place a local test in the translated patch used by the reflection estimate. -/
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

open MarkFlow
variable {q : Mesh 1} {s K c τ : ℝ} {j n w : ℕ}
variable {T : Field (Cells.fine o M) → ℂ} {z₀ : ℂ} {P : Cut o M}

open Torus.Bridge
variable {f : Site N → Probe} {S : Finset (Site N)}

def placeAt (r : ℕ) (x : Site N) := -(anchor r x)

lemma place_inj (N : Shape) (r : ℕ) : Function.Injective (placeAt (N:=N) r) := by
  intro x y e
  simpa only [placeAt,anchor,neg_inj,sub_right_inj] using e

def reader (H : Comparison.Test N) (U : Field N) : ℂ := H.w U

lemma Sensitive.boxed (h : Sensitive x r H) :
    Box (2*r+1) (shiftedTo (anchor r x) (reader H)) := by
  refine ⟨Complex.continuous_ofReal.measurable.comp (H.meas.comp (slide_law _).measurable),
    fun U => ?_,fun U V b => congrArg Complex.ofReal (h _ _ (around x b))⟩
  rw [shiftedTo,reader,Complex.norm_real]
  exact H.bdd _

lemma Sensitive.compl (h : Sensitive x r H) : Sensitive x r H.rest :=
  fun U V a => congrArg (1-·) (h U V a)

lemma Harmless.rare (h : Harmless x r t H) (p : 0 ≤ t) :
    Rare (2*r+1) t (shiftedTo (anchor r x) (reader H.rest)) := by
  intro U b
  by_contra! e
  apply b
  simp only [shiftedTo,reader,Comparison.Test.rest,h _ (nearby_faces U x p e.le),
    sub_self,Complex.ofReal_zero]

def siteMask (h : Sensitive x r H) := mask h.boxed 0

lemma site_exact (a : Sensitive x r H) (U : Field N) :
    (siteMask a).f (input (slide (placeAt r x) U)) = H.w U := by
  have z : slide (0:Site N) U = U := by
    funext e
    change U (e.1+0,e.2) = U e
    rw [add_zero]
  simp only [siteMask,mask,unpack_input,shiftedTo,placeAt,slide_twice,add_neg_cancel,z]
  simpa [coord,reader] using max_eq_left (H.lo U)

end YMCS.Marked.Shell.LocalPhase
end
