import FourStripInterchange

/-!
# The same limiting table from spatial and temporal separation
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.InfiniteBox.FourStrip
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
    {T R : Finset Vertex} {w : Mesh 1} {p : Fin m → Label} {sites : Fin m → Site N}
variable {P : Plan m}
variable {L : Period} {F : Fin n → Vertex × Fin m}
open ThermalBound (Scalar)
open Five.Exterior
variable {μ C : ℝ}
variable {G : Mesh 1 → Mesh 1}
variable {X : Coordinates m}
variable {D : Plan n} {Y : Coordinates n}

open Space
open scoped NNReal InnerProductSpace
open CommonTime (excited invariant Active Gap)
open Five.Exterior.LimitRank (Fast pref)
variable {F₀ : Period → ℝ} {z : ℝ}
  {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {φ : StateWord → E} {A : CommonTime.Flow E}

variable {ι : Type} [Fintype ι] {x y : StateWord}

open CrossTrace (Grid Tests Probe Cross earlyPart latePart duo prob)
variable {u v w₀ : ℕ} {β : ℝ}
variable {W Z : Fin m → StateWord} {M : Grid m}

variable {z' y' : StateWord} {J K : ℝ → StateWord}
  {U : Period → E →L[ℂ] E} {s₀ t₀ : ℝ≥0}

def copy (x : StateWord) (L : ℝ) := Space.travel x (axis 0 L)

lemma copy_data (x : StateWord) (L : ℝ) : (copy x L).data = shift x.data (axis 0 L) := by
  simp only [copy,Space.travel,flat_axial (by decide : (0:Axis) ≠ 2)]

lemma copy_short (h : Short c x) (L : ℝ) : Short c (copy x L) := by
  intro j
  simpa only [copy,Space.travel,shift,Space.flat,if_true,add_zero] using h j

lemma grouped_left (h : Short c x) (y : StateWord) :
    Grouped (fun L => bundle (copy_short h L) y) x (advance y (depth c)) := by
  intro L
  change Rel (stack (copy x L).data _) _
  rw [copy_data]
  exact Rel.refl _

lemma grouped_right (h : Short c y) (x : StateWord) :
    Grouped (fun L => bundle h (copy x L)) (advance x (depth c)) y := by
  intro L
  change Rel (stack y.data (move (copy x L).data ((c:ℝ)/3))) _
  rw [copy_data]
  have z : move (shift x.data (axis 0 L)) ((c:ℝ)/3) =
      shift (move x.data ((c:ℝ)/3)) (axis 0 L) := by
    unfold move shift
    congr 1
    funext i j
    ring
  erw [z]
  exact flip y.data (shift (move x.data ((c:ℝ)/3)) (axis 0 L))

def copies (W : Fin m → StateWord) (L : ℝ) (i : Fin m) := copy (W i) L

lemma short_copies (h : ∀ i, Short c (W i)) (L : ℝ) (i) : Short c (copies W L i) :=
  copy_short (h i) L

variable [CompleteSpace E]

def table (A : CommonTime.Flow E) (φ : StateWord → E) (k : 0 < c)
    (h : ∀ i, Short c (W i)) (t : ℕ) (i j : Idx m) :=
  ⟪band A φ k (W j.2) (h i.2) (depth c+t),
    band A φ k (W i.1) (h j.1) (depth c+t)⟫_ℂ

theorem two_limits (p : Scalar l r) (g : Theory l A φ)
    (k : 0 < c) (h : ∀ i, Short c (W i)) (i j : Idx m) :
    ∃ z, Tendsto (fun L => exchange A φ (short_copies h L) h i j) atTop (𝓝 z) ∧
      Tendsto (fun t => table A φ k h t i j) atTop (𝓝 z) := by
  have y := grouped_right (h i.2) (W i.1)
  have w := grouped_left (h j.1) (W j.2)
  obtain ⟨B,_,u⟩ := y.bounded p g
  obtain ⟨D,d,v⟩ := w.bounded p g
  obtain ⟨_,_,o,q⟩ := scalar_gap p
  exact exchange_limits (fun t : ℕ => separated p g k (h j.1) (h i.2) y w t)
    (uniform_error (q g) o d u v)

#print axioms copy_data
#print axioms copy_short
#print axioms grouped_left
#print axioms grouped_right
#print axioms short_copies
#print axioms two_limits

end YMCS.Marked.InfiniteBox.FourStrip
