import PeriodicFrozen

/-!
# A common fixed-mesh limit for all integer lifts and their translates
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

variable {T : RealTest S j W₀} {V₀ : α → Partial j}

open Five.Exterior.Counts (Thermodynamic)
open Five.Exterior.Slab.AlongTime.Pressure (retile)
open Torus.Bridge.Chart (dim)
variable {w : Mesh 1} {P : Pattern m} {μ : ℝ} {a₀ b₀ t₀ : α → ℕ}

variable {Z : Fin m → Axis → ℤ} {Z₀ : α → Fin m → Axis → ℤ}

def frozenValue (l : ℕ) (w : Mesh 1) (a : Plan m) (Z : Fin m → Axis → ℤ) :=
  limUnder atTop (fun j => recordAt l (retile w j) a Z)

lemma record_translate (l : ℕ) (w : Mesh 1) (a : Plan m) (Z : Fin m → Axis → ℤ)
    (v : Axis → ℤ) :
    recordAt l w a (fun j d => Z j d + v d) = recordAt l w a Z := by
  simp only [recordAt,Int.cast_add]
  exact (moment_shift w l a.labels (N:=w.sides) (fun j d => (Z j d:ℤ))
    (fun d => (v d:ℤ))).symm

lemma record_pattern (l : ℕ) (w : Mesh 1) (a : Plan m) (b : ∀ j d, 0 ≤ Z j d)
    (v : 2 ≤ n) :
    recordAt l (retile w n) a Z =
      valueAt w l ⟨a.labels,fun j d => (Z j d).toNat⟩ n n n := by
  rw [← retile_pattern w l _ v]
  simp only [Int.toNat_of_nonneg (b _ _)]
  rfl

lemma pattern_limit (g : Thermodynamic (beta 1 w.a) l n μ)
    (a : Plan m) (b : ∀ j d, 0 ≤ Z j d) :
    Tendsto (fun j => recordAt l (retile w j) a Z) atTop
      (𝓝 (thermodynamic w l ⟨a.labels,fun j d => (Z j d).toNat⟩)) := by
  refine (frozen g _ Corner.cubes).congr' ?_
  filter_upwards [eventually_ge_atTop 2] with j v
  exact (record_pattern l w a b v).symm

theorem frozen_value (g : Thermodynamic (beta 1 w.a) l n μ)
    (a : Plan m) (Z : Fin m → Axis → ℤ) :
    Tendsto (fun j => recordAt l (retile w j) a Z) atTop (𝓝 (frozenValue l w a Z)) := by
  have y : ∀ᶠ b : ℤ in atTop, ∀ j d, 0 ≤ Z j d + b := by
    refine eventually_all.mpr fun j => eventually_all.mpr fun d => ?_
    filter_upwards [eventually_ge_atTop (-Z j d)] with b t
    omega
  obtain ⟨b,c⟩ := y.exists
  have u := pattern_limit g a (Z:=fun j d => Z j d + b) c
  have z : (fun j => recordAt l (retile w j) a (fun j d => Z j d + b)) =
      (fun j => recordAt l (retile w j) a Z) :=
    funext fun _ => record_translate _ _ _ _ (fun _ => b)
  rw [z] at u
  rwa [frozenValue,u.limUnder_eq]

#print axioms record_translate
#print axioms record_pattern
#print axioms pattern_limit
#print axioms frozen_value

end YMCS.Marked.InfiniteBox.Periodic
