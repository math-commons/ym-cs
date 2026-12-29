import InertiaDichotomy

/-!
# Signed entries on a single lattice and a fixed positive margin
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

def bareEntry (l : ℕ) (x y : StateWord) (w : Mesh 1) :=
  let P := pair x.data y.data
  InfiniteBox.sign y.data * Torus.reading 1 l P.labels (roundedObservation w P.pos)

def bareTable (l : ℕ) (W : Fin m → StateWord) (w : Mesh 1) (t : ℕ) : TableOf m :=
  fun i j => bareEntry l (advance (W i) t) (advance (W j) t) w

def Margin (l : ℕ) (μ δ : ℝ) (W : Fin m → StateWord) (w : Mesh 1) :=
  Strict μ δ (bareTable l W w 0) (bareTable l W w 1)

variable {ι : Type} {J : Filter ι} {B₀ : ι → Mesh 1}

lemma bare_limit (q : TracksPlane l J B₀) (W : Fin m → StateWord) (t : ℕ) (i j : Fin m) :
    Tendsto (fun a => bareTable l W (B₀ a) t i j) J (𝓝 (atShift l W t i j)) := by
  have e := pair_inj (advance (W i) t).upper (advance (W j) t).upper
  exact (q _ e).const_mul (InfiniteBox.sign (advance (W j) t).data)

theorem Test.margin (q : TracksPlane l J B₀) (a : Test l μ W) :
    ∃ δ, 0 < δ ∧ ∀ᶠ i in J, Margin l μ δ W (B₀ i) := by
  obtain ⟨δ,p,h⟩ := Strict.margin a
  exact ⟨δ,p,h.stable (δ₀:=fun _ => δ)
    (X₁:=fun i => bareTable l W (B₀ i) 0) (X₂:=fun i => bareTable l W (B₀ i) 1)
    tendsto_const_nhds (bare_limit q W 0) (bare_limit q W 1)⟩

theorem from_margin (q : TracksPlane l J B₀) (p : 0 < δ)
    (h : ∃ᶠ i in J, Margin l μ δ W (B₀ i)) : Test l μ W := by
  intro z b
  have e (j : ℕ) := quad_limit (A:=fun i => bareTable l W (B₀ i) j)
    (Z:=fun _ => z) tendsto_const_nhds (bare_limit q W j)
  rw [zero_add]
  by_contra! t
  have a := lt_add_of_pos_left (exp (-μ)^2 * quad (atShift l W 0) z) p
  have u := (e 1).eventually_lt (((e 0).const_mul (exp (-μ)^2)).const_add δ) (t.trans_lt a)
  obtain ⟨i,x,y⟩ := (h.and_eventually u).exists
  exact (x z b).not_ge y.le

theorem margin_iff [J.NeBot] (q : TracksPlane l J B₀) :
    Test l μ W ↔ ∃ δ, 0 < δ ∧ ∃ᶠ i in J, Margin l μ δ W (B₀ i) := by
  refine ⟨fun a => ?_,fun ⟨_,p,h⟩ => from_margin q p h⟩
  obtain ⟨δ,p,h⟩ := a.margin q
  exact ⟨_,p,h.frequently⟩

#print axioms bare_limit
#print axioms Test.margin
#print axioms from_margin
#print axioms margin_iff

end YMCS.Marked.InfiniteBox.Inertia
