import SignedFiveFlatTarget
/-! Finite certificates for a large number of failures, without prescribed positions. -/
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

variable {η K : ℝ}

def violations (t : ℝ) (U : Field N) :=
  univ.filter fun x : Site N => ∃ i : Axis, t < Vacuum.defect (Torus.face U x (i+1) (i+2))

lemma mem_violations (U : Field N) (x : Site N) :
    x ∈ violations t U ↔ ∃ i : Axis, t < Vacuum.defect (Torus.face U x (i+1) (i+2)) := by
  simp [violations]

def required (S : Finset (Site N)) (t : ℝ) := siteLine S (allSignals N t)

lemma required_one (U : Field N) (b : S ⊆ violations t U) :
    (required S t).f (input U) = 1 := by
  rw [required,← hit_line]
  refine prod_eq_one fun x h => ?_
  obtain ⟨i,g⟩ := (mem_violations U x).mp (b h)
  exact local_failure _ i _ g

lemma prescribed (S : Finset (Site N)) (t : ℝ) : forcesAt S (required S t) t := by
  intro U h x e
  rw [required,← hit_line] at h
  exact (any_signal t).fire N _ (fun b => h
    (prod_eq_zero e (show (examine (allSignals N t) x).w U = 0 from b)))

def certificates (N : Shape) (d : ℕ) := powersetCard d (univ : Finset (Site N))

lemma certify_many (U : Field N)
    (z : f.f (input U) ≠ 0 → d ≤ (violations t U).card) :
    f.f (input U) ≤ ∑ S ∈ certificates N d, (required S t).f (input U) := by
  by_cases b : f.f (input U) = 0
  · rw [b]
    exact sum_nonneg fun _ _ => (required _ _).pos _
  obtain ⟨S,y,e⟩ := exists_subset_card_eq (z b)
  have g : S ∈ certificates N d := mem_powersetCard.mpr ⟨subset_univ S,e⟩
  exact (f.hi _).trans ((required_one U y).ge.trans
    (single_le_sum (fun i _ => (required i t).pos (input U)) g))

end YMCS.Marked.Shell.LocalPhase
end
