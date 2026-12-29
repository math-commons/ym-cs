import QuantizedLattice

/-!
# Clean products on three tori and convergence of the joint data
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

def jointFixed (l a d t : ℕ) (W Z : Fin m → StateWord) (i j : Idx m) :=
  pairValue l (sides ((a:ℝ)/3)) (placedTwo d t (Z i.2) (W i.1)) (placedTwo d t (Z j.2) (W j.1))

def Ready (a d t : ℕ) (W Z : Fin m → StateWord) :=
  ∀ i j : Idx m, Clear (pair (placedTwo d t (Z i.2) (W i.1))
    (placedTwo d t (Z j.2) (W j.1))) (sides ((a:ℝ)/3))

set_option maxHeartbeats 1000000 in
lemma joint_limit (l : ℕ) (z : 0 < a) (p : 0 < d) (q : 0 < t) (h : Ready a d t W Z) (i j) :
    Tendsto (fun w => jointLab w l a d t W Z i j) BoxControl.fine
      (𝓝 (jointFixed l a d t W Z i j)) := by
  have g : Tendsto (grid z) BoxControl.fine (approach thermalNode (sides ((a:ℝ)/3))) := by
    rw [← cube_periods]
    exact rect_limit _ _ _ BoxControl.shrinks
  simp only [jointLab,double_eq]
  have z₁ := FourStrip.read_limit l (h i j) g (fun _ => rfl) (fun _ => rfl)
    (cat_tracks (shifted_tracks (Z i.2).data p) (shifted_tracks (W i.1).data q))
    (cat_tracks (shifted_tracks (Z j.2).data p) (shifted_tracks (W j.1).data q))
  exact z₁


theorem common (S : Sizes a c d t v) (f : v = t+t)
    (h : ∀ i, Short c (W i)) (g : ∀ i, Short c (Z i)) (x : W o = empty) (y : Z o = empty)
    (l : ℕ) (j : 0 ≤ H) :
    ∀ᶠ w in BoxControl.fine, Quantize.Fits o (Quantize.rate (H^2/toll l a a t v w) (baseLab w l a v W))
      (Quantize.rate H (farLab w l a t d Z))
      (Quantize.rate (H^3/toll l a a t v w/toll l a a v a w) (jointLab w l a d t W Z)) := by
  filter_upwards [ready_all S h,ready_all S g] with w u k
  obtain ⟨p,b,t₁,z,q⟩ := S
  have o₁ := cut_sum w b (show d < t by omega)
  have x₁ := cut_sum w (show 0 < t by omega) (show t < a by omega)
  have b₁ := cut_sum w (show 0 < t by omega) (show t < v by omega)
  rw [show t-d = c by omega] at o₁
  rw [show a-t = v by omega] at x₁
  rw [show v-t = t by omega] at b₁
  exact at_cut (cut_sum w p t₁) o₁ x₁ b₁ u k x y l j f q

#print axioms joint_limit
#print axioms common

end YMCS.Marked.InfiniteBox.Quantized
