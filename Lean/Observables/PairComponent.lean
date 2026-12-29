import PairFourthCap

/-!
# Sector contributions to the second and fourth moments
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

def component (p : Label) (a : 0 < τ) (i : Fin d) :=
  ‖h.S.proj i (φ (probe p a))‖^2 / h.S.weight i

lemma component_nn (p : Label) (a : 0 < τ) (i : Fin d) : 0 ≤ component h p a i :=
  div_nonneg (sq_nonneg _) (h.S.weight_pos i).le

lemma component_proj (p : Label) (a : 0 < τ) (i : Fin d) :
    h.S.proj i (field L φ p a) = (component h p a i:ℂ) • h.S.vec i := by
  have w := (fixed_iff _).mp (Multiples.profile_fixed L φ (probe p a) (probe p a))
  rw [field,Choice.coord_proj h.scalar h.theory h.rep h.S i w,Choice.valueIn,
    Choice.reflected h.scalar h.theory h.rep,h.S.square h.scalar h.theory h.rep,
    component,Complex.ofReal_div]

lemma component_sq (p : Label) (a : 0 < τ) (i : Fin d) :
    h.S.proj i (R₀ (field L φ p a) (field L φ p a)) =
      (component h p a i:ℂ)^2 • h.S.vec i := by
  rw [Multiples.Sectors.proj,h.rep.assoc h.scalar h.theory,
    show R₀ (h.S.vec i) (field L φ p a) = _ from component_proj h p a i,
    Multiples.op_scale,show R₀ (h.S.vec i) (field L φ p a) = _ from component_proj h p a i,
    smul_smul,sq]

#print axioms component_nn
#print axioms component_proj
#print axioms component_sq

end YMCS.Marked.InfiniteBox.FiniteRead.Fusion.Strong.Eight
