import WickRegulator

/-!
# Frequent agreement to every accuracy on the signed regulator is necessary and sufficient
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical
namespace YMCS.Marked.InfiniteBox.FiniteRead.Fusion.Strong.Eight
open MeasureTheory
open Torus Torus.Rigid Torus.Bridge Cyclic
open Half Reversal Bridge.Plane LinkRP
open XJ XJ.Match XJ.Match.Cross.Gram.Board
open LengthChange (Port rect test count side mass square change)
open XJ.Match.Cross.Gram Shell.Unpaired
open Chart (dim)
open Padding
open BoxControl (full unit cut fine arm band length priceAt)
open ThermalBound (Scalar)
open Five Five.Exterior
open scoped InnerProductSpace ComplexConjugate ComplexOrder
variable {N : Shape} {r s t l n m : ℕ} {H K J ε : ℝ}
    {T R : Finset Vertex} {w : Mesh 1} {p : Fin m → Label} {x : Fin m → Site N}
variable {P : Plan m} {Z₀ : Period → ℝ} {α C : ℝ}

variable {F G : Field N → ℂ} {β : ℝ} {k : ℤ}
variable {ι : Type} {U : Filter ι} {A : ι → Plan m} {D : ι → ℝ}

variable {u v : ℝ}

open Free
variable {a b c d : ℕ}
open BoxControl (small quoted)
open LimitRank (Fast pref)
variable {z μ : ℝ} {E : ℕ → ℝ}


variable {q o : ℕ}

open Elementary (atom upright mixed diagonal signal mixed_sign diagonal_sign)
variable {p₀ : Label} {τ : ℝ}
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
variable {φ : StateWord → V} {L : CommonTime.Flow V}

variable {c₀ : Span}

open Space (axis)
open Multiples (profile merge)
open FourStrip (Rel)
open scoped NNReal
variable {e : Fin q ≃ T × Fin m}

variable [CompleteSpace V]
variable {B : ℕ → ℝ} {w₀ : ι → ℝ}

open FourStrip (stack)
variable {i₀ j₀ : Axis} {P₀ : Plan q}

variable {R₀ : V →L[ℂ] V →L[ℂ] V}

open Choice (Probability)
variable (h : Selected.Model l r d L φ R₀)
variable {Q₀ : Fin d → ℝ} {i : Fin d}

variable {X Y X₀ Y₀ : ℝ}

variable {R₁ : ℝ} {N₁ : ι → ℕ} {R₂ : ι → ℝ}
variable {κ : Type} {I : Filter κ} {d₁ : κ → ℝ}

def OnMeshes (I : Filter κ) (d : κ → ℝ) (l n : ℕ) (R : ℝ) :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ j in I, ∃ᶠ w in BoxControl.fine,
    dist (recorded l n R (d j) w) (expected R) < ε

theorem mesh_iff (b : 0 < R₁) (i : 0 < n) (p : ∀ᶠ j in I, 0 < d₁ j)
    (z : Tendsto d₁ I (𝓝 0)) :
    OnMeshes I d₁ l n R₁ ↔ Maxwell I d₁ l n R₁ := by
  haveI := BoxControl.fine_live
  have y := recorded_limit l b i p z
  rw [readings_iff]
  constructor
  · intro h
    refine Metric.tendsto_nhds.mpr fun ε e => ?_
    filter_upwards [y,h _ (half_pos e)] with j t u
    exact (le_of_tendsto_of_frequently (t.dist tendsto_const_nhds)
      (u.mono fun _ k => k.le)).trans_lt (half_lt_self e)
  intro h ε e
  filter_upwards [y,Metric.tendsto_nhds.mp h _ e] with j t u
  exact ((t.dist tendsto_const_nhds).eventually (gt_mem_nhds u)).frequently

def RegulatedTest (I : Filter κ) (d : κ → ℝ) (l : ℕ) :=
  ∀ m : ℕ, ∃ n R, m ≤ n ∧ (m:ℝ) ≤ R ∧ OnMeshes I d l n R

theorem mesh_test (p : ∀ᶠ j in I, 0 < d₁ j) (z : Tendsto d₁ I (𝓝 0)) :
    RegulatedTest I d₁ l ↔ WickTest I d₁ l := by
  constructor
  all_goals
    intro h m
    obtain ⟨n,R,x,y,t⟩ := h (m+1)
    have u := (Nat.cast_pos.mpr (Nat.succ_pos m)).trans_le y
    have v := mesh_iff (l:=l) u ((Nat.succ_pos m).trans_le x) p z
    exact ⟨n,R,by omega,by push_cast at y;linarith,by first | exact v.mp t | exact v.mpr t⟩

#print axioms mesh_iff
#print axioms mesh_test

end YMCS.Marked.InfiniteBox.FiniteRead.Fusion.Strong.Eight
