import PeriodicCylinder

/-!
# A continuous correction of approximate real weights to probabilities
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

def clipped (v : Fin n → ℝ) (i : Fin n) := max (v i) 0

def weightSum (v : Fin n → ℝ) := ∑ i, clipped v i

def normalize (q v : Fin n → ℝ) (i : Fin n) :=
  (clipped v i + (max 1 (weightSum v) - weightSum v) * q i) / max 1 (weightSum v)

lemma normalize_probability (a : Probability q) (v : Fin n → ℝ) :
    Probability (normalize q v) := by
  have b : 0 < max 1 (weightSum v) := lt_of_lt_of_le one_pos (le_max_left _ _)
  constructor
  · intro i
    exact div_nonneg (add_nonneg (le_max_right _ _)
      (mul_nonneg (sub_nonneg.mpr (le_max_right _ _)) (a.1 i))) b.le
  simp only [normalize,← sum_div,sum_add_distrib,← mul_sum,a.2,mul_one]
  change (weightSum v + (max 1 (weightSum v) - weightSum v)) / max 1 (weightSum v) = 1
  rw [add_sub_cancel,div_self b.ne']

lemma normalize_fix {v : Fin n → ℝ} (a : Probability v) (q : Fin n → ℝ) :
    normalize q v = v := by
  have h : clipped v = v := funext fun i => max_eq_left (a.1 i)
  funext i
  simp [normalize,weightSum,h,a.2]

lemma normalize_cont (q : Fin n → ℝ) : Continuous (normalize q) := by
  have c : Continuous (clipped (n:=n)) := continuous_pi fun i =>
    (continuous_apply i).max continuous_const
  have a : Continuous (weightSum (n:=n)) :=
    continuous_finsetSum _ fun i _ => (continuous_apply i).comp c
  refine continuous_pi fun i => Continuous.div ?_ (continuous_const.max a) ?_
  · exact ((continuous_apply i).comp c).add (((continuous_const.max a).sub a).mul continuous_const)
  intro v
  exact (lt_of_lt_of_le one_pos (le_max_left _ _)).ne'

#print axioms normalize_probability
#print axioms normalize_fix
#print axioms normalize_cont

end YMCS.Marked.InfiniteBox.Periodic
