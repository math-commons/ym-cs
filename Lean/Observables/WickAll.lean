import WickMesh
import ThinScalar

/-!
# Combining the two signed thermal traces and the two marked measurements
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

def Live (l r : ℕ) :=
  Scalar l r ∧ Constructed l ∧ Survives l ∧ 0 < Mass.gap l ∧
    ∀ {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
      {φ : StateWord → V} {L : CommonTime.Flow V} {R : V →L[ℂ] V →L[ℂ] V}
      {d : ℕ} (h : Selected.Model l r d L φ R) (q : Fin d → ℝ), Probability q → h.Physical q

theorem all_live (s : Scalar l r) (v : Ready l E n ε) (y : PassAll l r n (E n) ε) :
    Live l r := by
  have c := construct s
  obtain ⟨V,b,j,k,F,ψ,t⟩ := c.2.2
  obtain ⟨_,_,_,h,_⟩ := Selected.build s t
  have u := pass_all h v y (Q₀:=h.S.weight)
    ⟨fun i => (h.S.weight_pos i).le,h.S.total_weight s t h.rep⟩
  have z : CommonTime.Active F := by
    obtain ⟨x,q,a⟩ := u.1
    exact ⟨x.val,(h.excited x).mp q,fun e => a (Subtype.ext e)⟩
  refine ⟨s,c,(excitation F t.products t.shifts).mp z,u.2.1,?_⟩
  intro V _ _ _ φ L R d H q w
  exact pass_all H v y w

theorem two_inputs {S : ℝ} [I.NeBot] (o : 0 < r) (i : 0 < S)
    (f : ∃ᶠ t : ℝ in 𝓝[>] 0, OneSquare.Thin.Two 1 l S t (r+1/2))
    (p : ∀ᶠ j in I, 0 < d₁ j) (z : Tendsto d₁ I (𝓝 0))
    (a : RegulatedTest I d₁ l) : Live l r := by
  have s := (OneSquare.Thin.clovers o l i f).1
  obtain ⟨N,R,E,B,u⟩ := screen s
  obtain ⟨m,v⟩ := exists_nat_gt R
  obtain ⟨n,t,k,b,w⟩ := ((mesh_test p z).mp a) (max N m)
  have x := u n ((le_max_left ..).trans k) t
    (v.le.trans ((Nat.cast_le.mpr (le_max_right ..)).trans b))
  exact all_live s x.1 (x.2 p z w)

#print axioms all_live
#print axioms two_inputs

end YMCS.Marked.InfiniteBox.FiniteRead.Fusion.Strong.Eight
