import CloverShellConclusion
/-! One displaced link tile at a time, retaining the plaquette weights at all other marks. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate
namespace YMCS.Marked.Shell
open Torus Torus.Rigid Cyclic
open Stencil Replicas
variable {N M : Shape} {β a g R : ℝ} {k : ℤ} {n : ℕ}

variable {f h : Field N → ℂ} {L : Period} {t u v : ℝ}
open scoped Classical
variable {S T : Set (Site N)} {D : Field N → ℂ}
variable {B : Fin n → Set (Site N)} {F : Fin n → Field N → ℂ}
variable {δ ρ σ : ℝ} {x y z : Site N} {X : Samples n}
variable {J A : Set (Site N)} {C E : ℝ}
variable {ε : ℝ} {c : Fin n → Site N}
variable {l : Fin n} {b : Fin n → Site M} {w v' : Axis → ℤ}
variable {P Q : Tiles n → ℂ} {M₁ : Tiles 1 → ℂ}
variable {G μ : Fin n → Tiles 1 → ℂ}
variable {ι : Type*} {l₀ : Filter ι} {A : ι → Tiles n → ℂ} {e : Tiles n → ℝ}

def cross (p : Fin n → Label) (U V : Tiles n) (m : ℕ) (j : Fin n) :=
  if j.val < m then feature j (p j) V else feature j (p j) U

def varied (p : Fin n → Label) (U V : Tiles n) (m : ℕ) :=
  ∏ j, cross p U V m j

def restWeight (i : Fin n) (U V : Tiles n) :=
  ∏ j ∈ univ.erase i, if j.val < i.val then envelope (restrictOne j V)
    else envelope (restrictOne j U)

theorem vary_one (p : Fin n → Label) (U V : Tiles n) (i : Fin n) :
    ‖varied p U V i.val - varied p U V (i.val+1)‖ ≤
      ‖feature i (p i) U - feature i (p i) V‖ * restWeight i U V := by
  have a : (∏ j ∈ univ.erase i, cross p U V (i.val+1) j) =
      ∏ j ∈ univ.erase i, cross p U V i.val j := by
    refine prod_congr rfl fun j q => ?_
    have e := (mem_erase.mp q).1
    simp only [cross,show j.val < i.val + 1 ↔ j.val < i.val by omega]
  unfold varied
  rw [← mul_prod_erase _ (cross p U V i.val) (mem_univ i),
    ← mul_prod_erase _ (cross p U V (i.val+1)) (mem_univ i),a,← sub_mul,norm_mul,norm_prod]
  rw [show cross p U V i.val i = feature i (p i) U by simp [cross],
    show cross p U V (i.val+1) i = feature i (p i) V by simp [cross]]
  unfold restWeight
  refine mul_le_mul_of_nonneg_left (prod_le_prod (fun _ _ => norm_nonneg _) ?_) (norm_nonneg _)
  intro j _
  unfold cross
  simp only [feature_eq]
  split <;> exact probe_envelope _ _

def travel (p : Fin n → Label) (U V : Tiles n) :=
  ∑ i, ‖feature i (p i) U - feature i (p i) V‖ * restWeight i U V

theorem travel_bound (p : Fin n → Label) (U V : Tiles n) :
    ‖tensor p U - tensor p V‖ ≤ travel p U V := by
  have e : tensor p U = varied p U V 0 := by simp [tensor,test,varied,cross,feature_eq]
  have t : tensor p V = varied p U V n := by
    simp only [tensor,test,varied,cross,Fin.isLt,if_true,feature_eq]
  rw [e,t,← sum_range_sub' (varied p U V) n,← Fin.sum_univ_eq_sum_range]
  exact (norm_sum_le _ _).trans (sum_le_sum fun i _ => vary_one p U V i)

end YMCS.Marked.Shell
end
