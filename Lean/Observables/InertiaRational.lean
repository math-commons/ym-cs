import InertiaSites

/-!
# Exact stationary multiplicity at every valid positive rate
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

theorem Test.rational (s : Scalar l r) (a : Test l μ W) : Witness l m μ := by
  have b := Strict.stable (δ₀:=fun _ => 0)
    (X₁:=fun y => rawTable l W y 0) (X₂:=fun y => rawTable l W y 1)
    a tendsto_const_nhds (raw_tends s W 0) (raw_tends s W 1)
  choose q t using fun i => rational_tendsto (W i).data.pos
  have h : Tendsto (fun n : ℕ => (fun i => realSites (q i n) : ShapeAt W)) atTop
      (𝓝 (sitesAt W)) := tendsto_pi_nhds.mpr t
  obtain ⟨n,p,e⟩ := (h.eventually ((upper_near W).and b)).exists
  exact ⟨fun i => ⟨⟨(W i).count,(W i).data.labels,q i n⟩,p i⟩,e⟩

theorem lower [CompleteSpace E] (s : Scalar l r) (g : Theory l A φ) (v : 0 < μ)
    (a : m ≤ Module.finrank ℂ (fixedSpace A)) : Witness l m μ := by
  obtain ⟨W,h⟩ := lower_real s g v a
  exact h.rational s

theorem count_iff [CompleteSpace E] (s : Scalar l r) (g : Theory l A φ) (v : 0 < μ)
    (q : Gap A μ) : Witness l m μ ↔ m ≤ Module.finrank ℂ (fixedSpace A) :=
  ⟨Witness.upper s g q,lower s g v⟩

theorem any_rate [CompleteSpace E] (s : Scalar l r) (g : Theory l A φ) :
    (∀ μ : ℝ, 0 < μ → Witness l m μ) ↔ m ≤ Module.finrank ℂ (fixedSpace A) := by
  obtain ⟨_,μ,v,q⟩ := scalar_gap s
  exact ⟨fun b => (b μ v).upper s g (q g),fun b _ p => lower s g p b⟩

#print axioms Test.rational
#print axioms lower
#print axioms count_iff
#print axioms any_rate

end YMCS.Marked.InfiniteBox.Inertia
