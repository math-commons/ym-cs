import QuantizedPlane

/-!
# Spatially separating the two probes realizes the stationary algebra product
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.InfiniteBox.Quantized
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

open FourStrip
open Quantize (Pairs Table)
variable {o : Fin m}

open Multiples (Packet Represents merge merge_rel reorder representation)
variable [CompleteSpace E]
variable {R₀ : E →L[ℂ] E →L[ℂ] E}

lemma no_points (x : StateWord) (h : x.count = 0) : x = empty := by
  obtain ⟨n,⟨p,x⟩,k⟩ := x
  change n = 0 at h
  subst n
  have a : p = Fin.elim0 := funext fun i => Fin.elim0 i
  have b : x = Fin.elim0 := funext fun i => Fin.elim0 i
  subst p
  subst x
  rfl

lemma product_limit (p : Scalar l r) (g : Theory l A φ) (e : Represents A φ R₀)
    (h : Short c y) (x : StateWord) :
    Tendsto (fun L => vacuumPart A (φ (bundle h (copy x L)))) atTop
      (𝓝 (R₀ (vacuumPart A (φ x)) (vacuumPart A (φ y)))) := by
  let z := advance x (FourStrip.depth c)
  have k : Tendsto (fun L => vacuumPart A (φ (merge z y L))) atTop
      (𝓝 (R₀ (vacuumPart A (φ z)) (vacuumPart A (φ y)))) :=
    Multiples.product p g e (.atom z) (.atom y)
  have a : vacuumPart A (φ z) = vacuumPart A (φ x) := by
    unfold z
    rw [← g.shifts.2,Inertia.proj_time]
  rw [a] at k
  refine k.congr' ?_
  filter_upwards [merge_rel z y] with L i
  exact congrArg (vacuumPart A) (reorder g (i.trans (grouped_right h x L).symm))

def rows (A : CommonTime.Flow E) (φ : StateWord → E) (W : Fin m → StateWord) (i : Fin m) :=
  vacuumPart A (φ (W i))

def mulTable (R : E →L[ℂ] E →L[ℂ] E) (U V : Fin m → E) : Table m :=
  fun i j => ⟪R (U j.1) (V j.2),R (U i.1) (V i.2)⟫_ℂ

theorem mul_limit (p : Scalar l r) (g : Theory l A φ) (e : Represents A φ R₀)
    (h : ∀ i, Short c (Z i)) (W : Fin m → StateWord) (i j : Pairs m) :
    Tendsto (fun L => middle A φ h (copies W L) i j) atTop
      (𝓝 (mulTable R₀ (rows A φ W) (rows A φ Z) i j)) :=
  (product_limit p g e (h j.2) (W j.1)).inner (product_limit p g e (h i.2) (W i.1)) (𝕜:=ℂ)

#print axioms no_points
#print axioms product_limit
#print axioms mul_limit

end YMCS.Marked.InfiniteBox.Quantized
