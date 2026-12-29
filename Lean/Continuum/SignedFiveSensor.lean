import SignedFiveMirror
/-! A collection of localized marks, with repeated sites and overlapping supports allowed. -/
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

variable {Y₁ : Site N → Comparison.Test N}

def Sensors (r n : ℕ) (H : Comparison.Test N) :=
  ∃ (S : Finset (Site N)) (Y : Site N → Comparison.Test N),
    S.card ≤ n ∧ (∀ x, Sensitive x r (Y x)) ∧ H.w = (hit Y S).w

def optionalTest (E : Finset (Site N)) (Y : Site N → Comparison.Test N) (x : Site N) :=
  if x ∈ E then Y x else Comparison.Test.sure N

lemma optional_hit (S E : Finset (Site N)) (Y : Site N → Comparison.Test N)
    (b : E ⊆ S) (U : Field N) : (hit (optionalTest E Y) S).w U = (hit Y E).w U := by
  have e : S.filter (fun x => x ∈ E) = E := by
    ext x
    exact mem_filter.trans ⟨fun h => h.2,fun h => ⟨b h,h⟩⟩
  simp only [hit,optionalTest,apply_ite (fun X : Comparison.Test N => X.w U),Comparison.Test.sure]
  rw [← prod_filter,e]

lemma optional_loc (u : ∀ x, Sensitive x r (Y x)) (E : Finset (Site N)) (x : Site N) :
    Sensitive x r (optionalTest E Y x) := by
  rw [optionalTest]
  split
  · exact u _
  exact sensitive_sure _ _

lemma Sensors.mix (h : Sensors r n H) (g : Sensors r m J) :
    Sensors r (n+m) (pairTest H J) := by
  obtain ⟨S,A,a,b,c₀⟩ := h
  obtain ⟨E,B,u,v,z⟩ := g
  refine ⟨S ∪ E,fun x => pairTest (optionalTest S A x) (optionalTest E B x),
    (card_union_le _ _).trans (Nat.add_le_add a u),fun x U V e => ?_,?_⟩
  · exact congrArg₂ (· * ·) (optional_loc b S x U V e) (optional_loc v E x U V e)
  funext U
  simp only [pairTest,c₀,z]
  exact (congrArg₂ (· * ·) (optional_hit (S ∪ E) S A subset_union_left U)
    (optional_hit (S ∪ E) E B subset_union_right U)).symm.trans prod_mul_distrib.symm

end YMCS.Marked.Shell.LocalPhase
end
