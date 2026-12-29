import FourStripTracking

/-!
# The continuum crossing inequality before volume removal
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

def swapFixed (l a d t : ℕ) (W Z : Fin m → StateWord) (i j : Idx m) :=
  pairValue l (sides ((a:ℝ)/3)) (placedTwo d t (Z i.2) (W i.1)) (placedTwo d t (W j.1) (Z j.2))

def Clean (a d t : ℕ) (W Z : Fin m → StateWord) :=
  ∀ i j : Idx m, Clear (pair (placedTwo d t (Z i.2) (W i.1))
    (placedTwo d t (W j.1) (Z j.2))) (sides ((a:ℝ)/3))

set_option maxHeartbeats 1000000 in
lemma swap_limit (l : ℕ) (z : 0 < a) (p : 0 < d) (q : 0 < t) (h : Clean a d t W Z) (i j) :
    Tendsto (fun w => swapLab w l a d t W Z i j) BoxControl.fine
      (𝓝 (swapFixed l a d t W Z i j)) := by
  have g : Tendsto (grid z) BoxControl.fine (approach thermalNode (sides ((a:ℝ)/3))) := by
    rw [← cube_periods]
    exact rect_limit _ _ _ BoxControl.shrinks
  simp only [swapLab,double_eq]
  have z₁ := read_limit l (h i j) g (fun _ => rfl) (fun _ => rfl)
    (cat_tracks (shifted_tracks (Z i.2).data p) (shifted_tracks (W i.1).data q))
    (cat_tracks (shifted_tracks (W j.1).data p) (shifted_tracks (Z j.2).data q))
  exact z₁

def ClearAt (W : Fin m → StateWord) (L : Period) (u : ℝ) :=
  ∀ i j, Clear (pair (move (W i).data u) (move (W j).data u)) L

lemma base_limit (l : ℕ) (p : 0 < a) (k : 0 < v) (h : ClearAt W (periods a a v) 0) :
    CrossTrace.Tracks BoxControl.fine (fun w => baseLab w l a v W) (family l W (periods a a v) 0 0) := by
  have u : Tendsto (rectangle (arm k) (arm p) (arm p)) BoxControl.fine
      (approach thermalNode (periods a a v)) := rect_limit _ _ _ BoxControl.shrinks
  exact family_limit l W 0 h u (fun _ => rfl) (fun _ => rfl) (fun i => round (W i).data)
    (fun _ => by rw [move_zero];exact round_tracks _)

lemma far_limit (l : ℕ) (p : 0 < a) (k : 0 < t) (b : 0 < d)
    (h : ClearAt W (periods a a t) ((d:ℝ)/3)) :
    CrossTrace.Tracks BoxControl.fine (fun w => farLab w l a t d W)
      (family l W (periods a a t) ((d:ℝ)/3) ((d:ℝ)/3)) := by
  have u : Tendsto (rectangle (arm k) (arm p) (arm p)) BoxControl.fine
      (approach thermalNode (periods a a t)) := rect_limit _ _ _ BoxControl.shrinks
  exact family_limit l W _ h u (fun _ => rfl) (fun _ => rfl) (fun i => shifted (W i).data d)
    (fun _ => shifted_tracks _ b)

def Safe (a v d t : ℕ) (W : Fin m → StateWord) :=
  ClearAt W (periods a a v) 0 ∧ ClearAt W (periods a a t) ((d:ℝ)/3)

theorem fixed (f : Replicas.Profile l F₀) (S : Sizes a c d t v)
    (h : ∀ i, Short c (W i)) (g : ∀ i, Short c (Z i))
    (w : Safe a v d t W) (z : Safe a v d t Z) (y : Clean a d t W Z) (M : Grid m) :
    Test M (bill F₀ a a v a) (swapFixed l a d t W Z)
      (family l W (periods a a v) 0 0) (family l W (periods a a t) ((d:ℝ)/3) ((d:ℝ)/3))
      (family l Z (periods a a v) 0 0) (family l Z (periods a a t) ((d:ℝ)/3) ((d:ℝ)/3)) := by
  haveI := BoxControl.fine_live
  have u := common S h g l M
  obtain ⟨p,b,c₁,o,q⟩ := S
  have v₁ : 0 < v := by omega
  have t₁ : 0 < t := by omega
  have a₁ : 0 < a := by omega
  exact Test.limit (toll_limit f a₁ a₁ v₁ (by omega : v < a)) (swap_limit l a₁ b t₁ y)
    (base_limit l a₁ v₁ w.1) (far_limit l a₁ t₁ b w.2)
    (base_limit l a₁ v₁ z.1) (far_limit l a₁ t₁ b z.2) u

#print axioms swap_limit
#print axioms base_limit
#print axioms far_limit
#print axioms fixed

end YMCS.Marked.InfiniteBox.FourStrip
