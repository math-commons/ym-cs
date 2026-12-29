import FourStripLattice

/-!
# All sufficiently fine meshes on a common three-box family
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

structure Sizes (a c d t v : ℕ) : Prop where
  pos : 0 < c
  shift : 0 < d
  ends : c < v
  left : t = d+c
  whole : a = t+v

variable {S : Sizes a c d t v}

lemma ready_all (S : Sizes a c d t v) (h : ∀ i, Short c (W i)) :
    ∀ᶠ w in BoxControl.fine, All w a c v t W := by
  obtain ⟨p,b,f,z,q⟩ := S
  exact eventually_all.mpr fun i => (short_ready (v:=a) p (by omega) le_rfl (h i)).and
    ((short_ready (v:=v) p f.le (by omega) (h i)).and
    (short_ready (v:=t) p (by omega) (by omega) (h i)))

theorem common (S : Sizes a c d t v) (h : ∀ i, Short c (W i)) (g : ∀ i, Short c (Z i))
    (l : ℕ) (M : Grid m) :
    ∀ᶠ w in BoxControl.fine, Test M (toll l a a v a w) (swapLab w l a d t W Z)
      (baseLab w l a v W) (farLab w l a t d W) (baseLab w l a v Z) (farLab w l a t d Z) := by
  filter_upwards [ready_all S h,ready_all S g] with w u k
  obtain ⟨p,b,f,z,q⟩ := S
  have y := cut_sum w b (show d < t by omega)
  have x := cut_sum w (show 0 < t by omega) (show t < a by omega)
  rw [show t-d = c by omega] at y
  rw [show a-t = v by omega] at x
  rw [toll,show a-v = t by omega]
  exact at_cut (cut_sum w p f) y x u k l M

#print axioms ready_all
#print axioms common

end YMCS.Marked.InfiniteBox.FourStrip
