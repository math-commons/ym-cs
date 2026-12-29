import ChoiceCompare

/-!
# A variable long circle or the time-first cylinder on each spatial base
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory Real
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.InfiniteBox.Choice
open Cylinder
open Torus Torus.Rigid Torus.Bridge Cyclic
open Half Reversal Bridge.Plane LinkRP
open XJ XJ.Match XJ.Match.Cross.Gram.Board
open LengthChange (Port rect test count side mass square change)
open XJ.Match.Cross.Gram Shell.Unpaired
open Chart (dim)
open Padding
open BoxControl (full unit cut fine arm band length)
open Torus.ShortTrace Torus.ObservationGrid Five.Exterior
variable {N : Shape} {a b c d r s t l n m : ℕ} {H K : ℝ}
  {w : Mesh 1} {p : Fin m → Label} {x : Fin m → Site N}
  {P : Plan m} {D : Plan n} {L : Period} {G : Mesh 1 → Mesh 1}
  {X Y T U V μ C u v : ℝ} {A B : Beam} {Z₀ : Period → ℝ} {W : ℕ → ℝ} {f : ℝ → ℝ}
open Five.Exterior.LimitRank (Z)
variable {z : ℝ}
open LimitRank (Fast pref Uniform)
variable {sp : Spectrum (Stress.rect Z₀)} {κ η δ ε γ M ρ σ : ℝ} {i : ℕ}
variable {ι : Type*} {J : Filter ι} {B₀ : ι → Base} {times : ι → ℝ} {N₀ : ι → ℕ}


open scoped NNReal InnerProductSpace
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable {ψ : StateWord → E} {F : CommonTime.Flow E}
open CommonTime (invariant)
open ThermalBound (Scalar)
open FourStrip (contract total contract_limit linear)
variable {R : Fin m → StateWord} {c₀ : Fin m → ℂ}

open Space (vacuumPart)
open Multiples (Sectors Represents cardPair profile)
variable {S : Cylinder.Base} {ρ₀ : Option ℝ} {τ : ι → Option ℝ}
variable {χ : StateWord → ℂ} {R₀ : E →L[ℂ] E →L[ℂ] E}

def long (u : ℝ) : Option ℝ → Prop
  | none => True
  | some T => u ≤ T

def atTime (l : ℕ) (S : Cylinder.Base) (P : Plan m) : Option ℝ → ℂ
  | none => Cylinder.limit l S.x S.y P
  | some T => Cylinder.torus l S.x S.y P T

def law (l : ℕ) (S : Cylinder.Base) (τ : Option ℝ) (x : StateWord) := atTime l S x.data τ

def Schedule (J : Filter ι) (B : ι → Cylinder.Base) (N : ι → ℕ) (τ : ι → Option ℝ) :=
  Grows J B N ∧ ∀ᶠ i in J, long (anchorTime N i) (τ i)

lemma Schedule.refine (h : Schedule J B₀ N₀ τ) {K : Filter ι} (a : K ≤ J) :
    Schedule K B₀ N₀ τ := by
  obtain ⟨⟨t,M,r⟩,k⟩ := h
  exact ⟨⟨t.mono_left a,M,r.filter_mono a⟩,k.filter_mono a⟩

lemma late_separated (g : Grows J B₀ N₀) (h : Function.Injective P.pos) :
    ∀ᶠ i in J, Cylinder.Separated (B₀ i).x (B₀ i).y P := by
  filter_upwards [g.clear h] with i y
  exact (separated_iff (B₀ i).px (B₀ i).py).mpr ((eventually_ge_atTop _).mono y)

lemma Schedule.translate (h : Schedule J B₀ N₀ τ) (l : ℕ)
    (w : Function.Injective P.pos) (u : Period) :
    ∀ᶠ i in J, atTime l (B₀ i) P (τ i) = atTime l (B₀ i) (shift P u) (τ i) := by
  have q : Function.Injective (shift P u).pos := fun _ _ e => w (add_right_cancel e)
  filter_upwards [h.1.clear w,h.2,late_separated h.1 w,late_separated h.1 q] with i t a b c
  cases k : τ i with
  | none =>
    exact tendsto_nhds_unique ((tends l (B₀ i).px (B₀ i).py b).congr'
      ((eventually_ge_atTop _).mono fun T v => translation l (t T v) u))
      (tends l (B₀ i).px (B₀ i).py c)
  | some T =>
    rw [k] at a
    exact translation l (t T a) u

lemma Schedule.unit (h : Schedule J B₀ N₀ τ) (l : ℕ) :
    ∀ᶠ i in J, law l (B₀ i) (τ i) empty = 1 := by
  filter_upwards [h.1.clear empty.upper.1,h.2,late_separated h.1 empty.upper.1] with i t a b
  cases k : τ i with
  | none =>
    exact tendsto_nhds_unique ((tends l (B₀ i).px (B₀ i).py b).congr'
      ((eventually_ge_atTop _).mono fun T v => empty_mean l empty.data (t T v))) tendsto_const_nhds
  | some T =>
    rw [k] at a
    exact empty_mean l empty.data (t T a)

#print axioms Schedule.refine
#print axioms late_separated
#print axioms Schedule.translate
#print axioms Schedule.unit

end YMCS.Marked.InfiniteBox.Choice
