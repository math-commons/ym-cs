import PeriodicSimplex

/-!
# Replace one missing basis reading by the exact unit equation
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

abbrev Partial (i : Fin m) := {j : Fin m // j ≠ i} → ℂ

def few (i : Fin m) (R : Fin m → StateWord) (χ : StateWord → ℂ) : Partial i :=
  fun j => χ (R j.val)

def insertZero (i : Fin m) (v : Partial i) (j : Fin m) :=
  if h : j = i then 0 else v ⟨j,h⟩

def fill (i : Fin m) (c : Fin m → ℂ) (v : Partial i) (j : Fin m) :=
  if j=i then (1 - ∑ k ∈ univ.erase i, c k * insertZero i v k) / c i
  else insertZero i v j

lemma fill_cont (i : Fin m) (c : Fin m → ℂ) : Continuous (fill i c) := by
  have z (j) : Continuous (fun v => insertZero i v j) := by
    by_cases w : j=i
    · simp only [insertZero,dif_pos w]
      exact continuous_const
    simp only [insertZero,dif_neg w]
    exact continuous_apply _
  apply continuous_pi
  intro j
  by_cases w : j=i
  · simp only [fill,if_pos w]
    exact (continuous_const.sub (continuous_finsetSum _ fun k _ =>
      continuous_const.mul (z k))).div_const _
  simp only [fill,if_neg w]
  exact z j

lemma fill_exact (a : sumAt c R χ = 1) (b : c i ≠ 0) :
    fill i c (few i R χ) = χ ∘ R := by
  funext j
  by_cases h : j=i
  · subst j
    rw [fill,if_pos rfl,div_eq_iff b,mul_comm,sub_eq_iff_eq_add,← a,Choice.sumAt,
      ← add_sum_erase _ _ (mem_univ i)]
    congr 1
    refine sum_congr rfl fun j t => ?_
    simp only [insertZero,dif_neg (mem_erase.mp t).1,few]
  simp only [fill,if_neg h,insertZero,dif_neg h,few,Function.comp_apply]

lemma few_tends (g : Choice.Converges φ A χ) (i : Fin m) (R : Fin m → StateWord) :
    Tendsto (fun k => few i R (A k)) φ (𝓝 (few i R χ)) :=
  tendsto_pi_nhds.mpr fun _ => g _

#print axioms fill_cont
#print axioms fill_exact
#print axioms few_tends

end YMCS.Marked.InfiniteBox.Periodic
