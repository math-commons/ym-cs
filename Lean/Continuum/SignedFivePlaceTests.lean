import SignedFiveCalmPull
/-! Place the lifted tests at the block starts, with unit tests at the remaining sites. -/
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

def stationed (o : ℕ+) (W : Field M) (A : Site M → Comparison.Test M) :=
  Function.extend (Cells.start o) (fun i => liftTest o W (A i))
    (fun _ => Comparison.Test.sure _)

lemma begin_inj (o : ℕ+) (M : Shape) : Function.Injective (Cells.start (M:=M) o) :=
  Function.LeftInverse.injective (Cells.parent_start (M:=M) (l:=o))

lemma stationed_at (o : ℕ+) (W : Field M) (A : Site M → Comparison.Test M) (i : Site M) :
    stationed o W A (Cells.start o i) = liftTest o W (A i) :=
  (begin_inj _ _).extend_apply _ _ _

lemma stationed_exact (o : ℕ+) (W : Field M) (A : Site M → Comparison.Test M)
    (U : Field (Cells.fine o M)) :
    (hit (stationed o W A) univ).w U = (hit A univ).w (W * Vacuum.predict o M U) := by
  let S := univ.image (Cells.start (M:=M) o)
  have e (x) (_ : x ∈ univ) (g : x ∉ S) : (stationed o W A x).w U = 1 := by
    have b : ¬∃ i, Cells.start o i = x := by simpa [S] using g
    rw [stationed,Function.extend_apply' _ _ _ b]
    rfl
  simp only [hit]
  rw [← prod_subset (subset_univ S) e]
  unfold S
  rw [prod_image (begin_inj _ _).injOn]
  exact prod_congr rfl fun i _ => by rw [stationed_at]; rfl

def exposure (o : ℕ+) (r : ℕ) (W : Field M) (ρ : ℝ) (D : Finset (Site M)) :=
  (D ∪ touched r W ρ).image (Cells.start o)

lemma Mild.station (h : Mild r t D A) (o : ℕ+) (W : Field M) (b : 0 ≤ t) :
    Mild (distanceIn o r) (portion o*t) (exposure o r W (portion o*t) D) (stationed o W A) := by
  constructor
  · intro x
    by_cases e : ∃ i, Cells.start o i = x
    · obtain ⟨i,rfl⟩ := e
      rw [stationed_at]
      exact (h.loc i).pull o W
    rw [stationed,Function.extend_apply' _ _ _ e]
    exact fun _ _ _ => rfl
  intro x a
  by_cases e : ∃ i, Cells.start o i = x
  · obtain ⟨i,rfl⟩ := e
    rw [stationed_at]
    have g : i ∉ D ∪ touched r W (portion o*t) := fun v => a (mem_image_of_mem _ v)
    rw [mem_union,not_or] at g
    exact (h.safe i g.1).pull (h.loc i) b g.2
  rw [stationed,Function.extend_apply' _ _ _ e]
  exact fun _ _ => rfl

end YMCS.Marked.Shell.LocalPhase
end
