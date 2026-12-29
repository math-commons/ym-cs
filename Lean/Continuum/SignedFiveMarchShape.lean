import SignedFiveMarchRetains
import SignedFiveGrids
/-! A history of a prescribed length exists exactly when the sides have the required factors. -/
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

variable {C : Channel q.sides M}

lemma fine_identity (N : Shape) : Cells.fine 1 N = N := by
  funext i
  exact one_mul _

lemma fine_layer (o : ℕ+) (d : ℕ) (M : Shape) :
    Cells.fine (o^(d+1)) M = Cells.fine (o^d) (Cells.fine o M) := by
  funext i
  simp only [Cells.fine,pow_succ,mul_assoc]

lemma March.shape (h : March o τ q d C) : q.sides = Cells.fine (o^d) M := by
  induction h with
  | start => rw [pow_zero,fine_identity]
  | next _ _ ih => rw [fine_layer]; exact ih

lemma march_possible (p : 0 < τ) (e : q.sides = Cells.fine (o^d) M) :
    ∃ C : Channel q.sides M, March o τ q d C := by
  induction d generalizing M with
  | zero =>
    rw [pow_zero,fine_identity] at e
    subst M
    exact ⟨_,.start⟩
  | succ d ih =>
    rw [fine_layer] at e
    obtain ⟨C,h⟩ := ih e
    exact ⟨_,h.next (scale_positive _ _ _ p)⟩

def HasBlocks (o : ℕ+) (q : Mesh 1) (d : ℕ) := ∀ i, o.val^d ∣ (q.sides i).val

lemma blocks_fit (a : HasBlocks o q d) : Fits (o^d) q.sides := by
  apply fits_of_dvd
  simpa [HasBlocks] using a

lemma blocks_earlier (a : HasBlocks o q d) (b : m ≤ d) : HasBlocks o q m :=
  fun i => dvd_trans (pow_dvd_pow _ b) (a i)

end YMCS.Marked.Shell.LocalPhase
end
