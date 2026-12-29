import InertiaLower

/-!
# A common rational approximation for all entries of both forms
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.InfiniteBox.Inertia
open Torus Torus.Rigid Torus.Bridge Cyclic
open Half Reversal Bridge.Plane LinkRP
open XJ XJ.Match XJ.Match.Cross.Gram.Board
open LengthChange (Port rect test count side mass square change)
open XJ.Match.Cross.Gram Shell.Unpaired
open Chart (dim)
open Padding
open BoxControl (full unit cut fine arm band length)
open Real
variable {N : Shape} {a b c d r s t l n m : ℕ} {H K : ℝ}
    {T R : Finset Vertex} {w : Mesh 1} {p : Fin m → Label} {x : Fin m → Site N}
variable {P : Plan m}
variable {L : Period} {F : Fin n → Vertex × Fin m}
open ThermalBound (Scalar)
open Five.Exterior
variable {μ C : ℝ}
variable {G : Mesh 1 → Mesh 1}
variable {X : Coordinates m}
variable {D : Plan n} {Y : Coordinates n}

open scoped NNReal InnerProductSpace
open CommonTime (excited invariant Active Gap)
open Five.Exterior.LimitRank (Fast pref)
variable {F₀ : Period → ℝ} {z : ℝ}
  {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {φ : StateWord → E} {A : CommonTime.Flow E}

variable {p₀ : Label} {u v b₀ d₀ : Period} {i j : Fin m}
variable {V W : Locations m} {z₁ z₂ : ℝ} {t₀ t₁ : ℝ≥0} {k : Axis}
variable {p₁ : Label} {X₀ Y₀ τ R₀ : ℝ} {α : ℝ≥0}
variable {b₁ b₂ : Bool} {x₁ x₂ t₂ t₃ t₄ : ℝ}

open Elementary
variable {f : ℕ → ℝ} {ν B : ℝ} {w₀ : StateWord} {j₀ : ℕ}

variable {X₁ X₂ : StateWord} {U : Period → E →L[ℂ] E} {w₁ w₂ : E}

open Space Mass
variable {L₀ L₁ : TableOf m} {δ : ℝ} {W : Fin m → StateWord}

abbrev ShapeAt (W : Fin m → StateWord) := ∀ i, Locations (W i).count

def sitesAt (W : Fin m → StateWord) : ShapeAt W := fun i => (W i).data.pos

def raw (W : Fin m → StateWord) (y : ShapeAt W) (i : Fin m) : Plan (W i).count :=
  ⟨(W i).data.labels,y i⟩

def rawTable (l : ℕ) (W : Fin m → StateWord) (y : ShapeAt W) (t : ℕ) : TableOf m :=
  fun i k => gram l (move (raw W y i) (t:ℝ≥0)) (move (raw W y k) (t:ℝ≥0))

lemma raw_positions (W : Fin m → StateWord) (t : ℕ) (i k : Fin m) :
    Continuous (fun y : ShapeAt W =>
      (pair (move (raw W y i) (t:ℝ≥0)) (move (raw W y k) (t:ℝ≥0))).pos) := by
  refine continuous_pi fun a => continuous_pi fun j => ?_
  induction a using Fin.addCases
  · simp only [pair,move,shift,raw,Fin.append_left]
    fun_prop
  simp only [pair,move,shift,raw,Fin.append_right,Function.comp_apply,negateTime]
  split <;> fun_prop

lemma raw_tends (s : Scalar l r) (W : Fin m → StateWord) (t : ℕ) (i k : Fin m) :
    Tendsto (fun y => rawTable l W y t i k) (𝓝 (sitesAt W)) (𝓝 (atShift l W t i k)) := by
  have a := pair_inj (advance (W i) t).upper (advance (W k) t).upper
  have b := (plane_continuous s (Fin.append (W i).data.labels (W k).data.labels) a).tendsto
  exact (b.comp ((raw_positions W t i k).tendsto (sitesAt W))).const_mul (InfiniteBox.sign (W k).data)

lemma upper_near (W : Fin m → StateWord) :
    ∀ᶠ y in 𝓝 (sitesAt W), ∀ i, Upper (raw W y i) := by
  refine eventually_all.mpr fun i => ?_
  have e := (continuous_apply (A:=fun i => Locations (W i).count) i).tendsto (sitesAt W)
  refine (e.eventually (nearby_injective (W i).upper.1)).and (eventually_all.mpr fun j => ?_)
  exact (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp e j) 2).eventually (lt_mem_nhds ((W i).upper.2 j))

#print axioms raw_positions
#print axioms raw_tends
#print axioms upper_near

end YMCS.Marked.InfiniteBox.Inertia
