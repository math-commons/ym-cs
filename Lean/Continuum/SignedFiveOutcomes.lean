import SignedFiveEndRead
/-! Local randomized measurements with any finite set of labels. -/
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

variable {cap : Mesh 1 → ℕ} {θ : ℝ}

variable {F₀ G₀ : Field (Cells.fine o M) → ℂ}
variable {J : Comparison.Test N} {g₀ : Comparison.Test M}

variable {P₁ P₂ : Field M → ℂ}

variable {ι : Type} [Fintype ι] {Z₁ : ι → Comparison.Test N} {Z₂ : ι → Comparison.Test M}

structure Outcomes (x : Site N) (r : ℕ) (Z₁ : ι → Comparison.Test N) : Prop where
  loc : ∀ i, Sensitive x r (Z₁ i)
  total : ∀ U, ∑ i, (Z₁ i).w U = 1

def Outcomes.event (h : Outcomes x r Z₁) (S : Finset ι) : Comparison.Test N where
  w U := ∑ i ∈ S, (Z₁ i).w U
  meas := Finset.measurable_sum _ fun i _ => (Z₁ i).meas
  lo U := sum_nonneg fun i _ => (Z₁ i).lo U
  hi U := (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ => (Z₁ i).lo U)).trans_eq
    (h.total U)

lemma Outcomes.sensitive (h : Outcomes x r Z₁) (S : Finset ι) :
    Sensitive x r (h.event S) :=
  fun U V a => sum_congr rfl fun i _ => h.loc i U V a

lemma Outcomes.read (h : Outcomes x r Z₁) (S : Finset ι) (f : Integrable F (prior N)) :
    inspect F (h.event S) = ∑ i ∈ S, inspect F (Z₁ i) := by
  simp only [inspect,Outcomes.event,Finset.sum_smul]
  exact integral_finsetSum _ fun i _ => mark_int f (Z₁ i)

lemma Outcomes.mass (h : Outcomes x r Z₁) (f : Integrable F (prior N)) :
    ∑ i, inspect F (Z₁ i) = inspect F (Comparison.Test.sure N) := by
  rw [← h.read univ f]
  exact inspect_eq _ (h.total)

end YMCS.Marked.Shell.LocalPhase
end
