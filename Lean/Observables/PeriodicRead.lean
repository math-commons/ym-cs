import PeriodicComponents

/-!
# Recover the normalized data of a mixture by a real matrix equation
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

abbrev Readings (j : Fin n) := {k : Fin n // k ≠ j} → ℝ

def extract (j : Fin n) (e : Fin n → Bool) (v : Partial j) : Readings j :=
  fun k => component (e k.val) (v k)

def augment (j : Fin n) (v : Readings j) (k : Fin n) : ℂ :=
  if a : k=j then 1 else v ⟨k,a⟩

def readingTable (S : Sectors F ψ R₀ n) (W : Fin n → StateWord) (j : Fin n) (e : Fin n → Bool) :=
  restrictRows (table S (unitList j W)) (univ.erase j) e

lemma component_cont (b : Bool) : Continuous (component b) := by
  cases b
  · exact Complex.continuous_re
  exact Complex.continuous_im

lemma extract_cont (j : Fin n) (e : Fin n → Bool) : Continuous (extract j e) :=
  continuous_pi fun k => (component_cont (e k.val)).comp (continuous_apply k)

lemma augment_cont (j : Fin n) : Continuous (augment j) := by
  apply continuous_pi
  intro k
  by_cases a : k=j
  · simp only [augment,dif_pos a]
    exact continuous_const
  simp only [augment,dif_neg a]
  exact Complex.continuous_ofReal.comp (continuous_apply _)

lemma component_sum (q : Fin n → ℝ) (b : Bool) (v : Fin n → ℂ) :
    (component b (∑ i, (q i:ℂ) * v i) : ℂ) = ∑ i, (component b (v i):ℂ) * (q i:ℂ) := by
  cases b <;> simp [component,Complex.re_sum,Complex.im_sum,mul_comm]

theorem table_mul (h : Model l r n F ψ R₀) (W : Fin n → StateWord)
    (j : Fin n) (e : Fin n → Bool) (a : Probability q) :
    augment j (extract j e (few j W (mixture h.S q))) =
      readingTable h.S W j e *ᵥ (fun i => (q i:ℂ)) := by
  funext k
  by_cases w : k=j
  · subst k
    simp [augment,readingTable,restrictRows,table,unitList,mulVec,dotProduct,h.unit,
      ← Complex.ofReal_sum,a.2]
  simp only [augment,extract,few,readingTable,mulVec,dotProduct,restrictRows,
    Matrix.of_apply,mem_erase,mem_univ,and_true,w,ne_eq,not_false_eq_true,if_true,
    partRow,table,unitList,Choice.mixture]
  exact component_sum q _ _

#print axioms component_cont
#print axioms extract_cont
#print axioms augment_cont
#print axioms component_sum
#print axioms table_mul

end YMCS.Marked.InfiniteBox.Periodic
