import QuantizeRows

/-!
# Stable realizability under all linear substitutions preserving the blank
-/
set_option autoImplicit false
noncomputable section
open MeasureTheory Finset Matrix Filter
open scoped Topology ComplexConjugate Classical ComplexOrder MatrixOrder
namespace YMCS.Marked.Quantize
open Torus Torus.Rigid Torus.Bridge
open WilsonSlice TimeCycle Plane Strip
open Torus.Vacuum.Forest.Coupling
open Chart (dim height)
open LengthChange
variable {N : Shape} {a b j r s l n m t : ℕ} {β : ℝ} {k : ℤ}
variable {I J S : Type} [Fintype I] [Fintype J] [Fintype S]
variable {F : AllMat (Row N) → Mat J} {p : 0 ≤ β} {h : Amplifies (fun z => z^l) F}

open Padding
variable {u v w c d : ℕ}


open scoped Matrix.Norms.Frobenius
variable {x y z : ℝ}

open CrossTrace (Grid Tests Probe approx raw prob Tracks duo earlyPart latePart)


variable {o : Fin m} {P Q : Grid m} {D : Table m}
variable {α : Type} {L : Filter α} {P' Q' : α → Grid m} {D' : α → Table m}

open InfiniteBox.FourStrip (contract contract_limit)
variable {t₀ : Fin n} {U : Fin n → Fin m → ℂ}

lemma pull_sample (s : Sample o) (h : keep U t₀ o) :
    Fits t₀ (pull U s.read.1) (pull U s.read.2.1) (pull (two U) s.read.2.2) := by
  unfold keep at h
  letI := s.finite
  let A := fun i => ∑ j, U i j • s.front j
  let B := fun i => ∑ j, U i j • s.back j
  have x : A t₀ = s.front o := by simp [A,h,ite_smul]
  have y : B t₀ = s.back o := by simp [B,h,ite_smul]
  have a : (B t₀)ᴴ = B t₀ := by rw [y,s.blank]
  have b : A t₀ = B t₀ * B t₀ := by rw [x,y,s.power]
  have j : (pull U s.read.1,pull U s.read.2.1,pull (two U) s.read.2.2) = tables A B := by
    refine Prod.ext (funext fun i => funext fun k => ?_)
      (Prod.ext (funext fun i => funext fun k => ?_) (funext fun i => funext fun k => ?_))
    · exact (gram_row s.front (U i) (U k)).symm
    · exact (gram_row s.back (U i) (U k)).symm
    simp only [tables,A,B,product_row s.front s.back U i,product_row s.front s.back U k]
    exact (gram_row (fun p : Pairs m => s.front p.1 * s.back p.2)
      (two U i) (two U k)).symm
  rw [Fits,j]
  exact fits A B a b

theorem Fits.compress (f : Fits o P Q D) (h : keep U t₀ o) :
    Fits t₀ (pull U P) (pull U Q) (pull (two U) D) := by
  obtain ⟨s,a,b,c⟩ := f.samples
  exact Fits.limit (L:=atTop (α:=ℕ))
    (P':=fun n => pull U (s n).read.1) (Q':=fun n => pull U (s n).read.2.1)
    (D':=fun n => pull (two U) (s n).read.2.2)
    (fun i j => contract_limit _ _ a) (fun i j => contract_limit _ _ b)
    (fun i j => contract_limit _ _ c) (.of_forall fun n => pull_sample (s n) h)

#print axioms pull_sample
#print axioms Fits.compress

end YMCS.Marked.Quantize
