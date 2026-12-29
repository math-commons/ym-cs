import PeriodicDecide

/-!
# The character matrix stays invertible when the omitted word is replaced by the unit
-/
set_option autoImplicit false
noncomputable section
open MeasureTheory Finset Filter
open scoped Topology ComplexConjugate Classical ComplexOrder NNReal InnerProductSpace
namespace YMCS.Marked.InfiniteBox.Periodic
open Torus Torus.Bridge Torus.Rigid
open Discrete
open Corner.Clover (Growing Tracks recordAt)
open Choice (Converges mixture Probability Tests sumAt character)
open Selected (Model)
open Multiples (Sectors)
variable {α β : Type*} {φ : Filter α} {η : α → Filter β} {G : α → Mesh 1}
variable {r s n m l : ℕ} {a : Plan m} {D : Period} {u : Period}
variable {O : α → Observation 1 m} {Y : α → Locations m} {D₀ : α → Period}
variable {p : Fin m → Label} {ξ : Locations m}
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable {F : CommonTime.Flow E} {ψ : StateWord → E} {R₀ : E →L[ℂ] E →L[ℂ] E}
variable {h : Model l r n F ψ R₀} {S : Sectors F ψ R₀ n} {q : Fin n → ℝ}
variable {A : α → StateWord → ℂ} {C : β → StateWord → ℂ} {f : α → ℂ} {g : β → ℂ}
variable {V : Ultrafilter α} {W : Ultrafilter β}
variable {χ : StateWord → ℂ} {x : StateWord} {R : Fin m → StateWord}

open Torus.ObservationGrid (cell)
variable {B : α → Cylinder.Base} {τ : α → Option ℝ}

variable {i : Fin m} {c : Fin m → ℂ}

variable {U : α → Partial i} {K : Estimator S i R}

open Matrix
variable {W₀ : Fin n → StateWord} {j : Fin n} {M : Matrix (Fin n) (Fin n) ℂ}

def unitList (j : Fin n) (W : Fin n → StateWord) (k : Fin n) :=
  if k=j then empty else W k

def table (S : Sectors F ψ R₀ n) (W : Fin n → StateWord) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun i k => character S k (W i)

def combine (S : Sectors F ψ R₀ n) (v : Fin n → ℂ) : E →ₗ[ℂ] ℂ :=
  ∑ k, v k • Choice.integrate S (Selected.point k)

lemma combine_row (h : Model l r n F ψ R₀) (v : Fin n → ℂ) (W : Fin n → StateWord) (k : Fin n) :
    combine h.S v (Space.vacuumPart F (ψ (W k))) = (table h.S W *ᵥ v) k := by
  simp only [combine,LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul,
    Choice.law_of_integral _ _ _,h.point_law,mulVec,dotProduct,table,Matrix.of_apply]
  exact sum_congr rfl fun _ _ => mul_comm _ _

lemma combine_vec (h : Model l r n F ψ R₀) (v : Fin n → ℂ) (k : Fin n) :
    combine h.S v (h.S.vec k) = v k := by
  simp [combine,LinearMap.sum_apply,Choice.integral_vec h.scalar h.theory h.rep,Selected.point,apply_ite Complex.ofReal]

theorem table_det (h : Model l r n F ψ R₀) (b : Choice.Tests F ψ W₀ j) :
    (table h.S (unitList j W₀)).det ≠ 0 := by
  intro u
  obtain ⟨v,p,a⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr u
  let D := combine h.S v
  let f := fun x => D (Space.vacuumPart F (ψ x))
  have z (k) : f (unitList j W₀ k) = 0 := (combine_row h v _ k).trans (congrFun a k)
  have d : Choice.RepresentsLaw F ψ D f := fun _ => rfl
  have g : Choice.RepresentsLaw F ψ 0 (fun _ => 0) := fun _ => rfl
  have c : f = (fun _ => 0) := by
    apply b.detect h.theory d g
    · simpa [unitList] using z j
    exact fun k e => by simpa only [unitList,if_neg e] using z k
  apply p
  funext k
  obtain ⟨y,t⟩ := b.1.2 _ (h.S.joint k).1
  rw [← combine_vec h v k,← t,d.eval,c]
  simp [Choice.sumAt]

#print axioms combine_row
#print axioms combine_vec
#print axioms table_det

end YMCS.Marked.InfiniteBox.Periodic
