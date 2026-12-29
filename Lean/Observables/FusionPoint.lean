import FusionLimit

/-!
# A fused pair tests arbitrarily high energies in the excited subspace
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical
namespace YMCS.Marked.InfiniteBox.FiniteRead.Fusion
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
variable {N : Shape} {a b c d r s t l n m : ℕ} {H K J ε : ℝ}
    {T R : Finset Vertex} {w : Mesh 1} {p : Fin m → Label} {x : Fin m → Site N}
variable {P : Plan m} {Z₀ : Period → ℝ} {α C : ℝ}

variable {F G : Field N → ℂ} {β : ℝ} {k : ℤ}
variable {ι : Type} {U : Filter ι} {A : ι → Plan m} {D : ι → ℝ}

open Elementary
open scoped NNReal
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
variable {φ : StateWord → V} {L : CommonTime.Flow V}
variable {label : Label} {τ : ℝ} {s : ℝ≥0} {g : Period} {z : ℂ}
variable {time : ι → ℝ} {center : ι → Period}

def normalPair (p : Label) (t : ℝ) (b : Period) := shift (upright p t) b

def state (φ : StateWord → V) (p : Label) (a : 0 < τ) :=
  φ (point p (clock τ) (by rwa [clock_two]))

lemma point_norm (h : Theory l L φ) (p : Label) (a : 0 < τ) (b : Period) :
    ‖InfiniteBox.plane l (normalPair p τ b)‖ = ‖state φ p a‖^2 := by
  have i : Function.Injective (upright p τ).pos :=
    pair_inj (atom_upper p (u:=clock τ) (by rwa [clock_two]))
      (atom_upper p (u:=clock τ) (by rwa [clock_two]))
  unfold normalPair
  rw [← plane_translate l i b]
  have e := congrArg norm (signed_self h p a)
  have y : ‖parity 2 p‖ = 1 := by unfold parity;split <;> simp
  rw [norm_mul,y,one_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (norm_nonneg _)] at e
  exact e

lemma exchange (h : Theory l L φ) (p : Label) (a : 0 < τ) (u : 0 < s) :
    L.T s (state φ p a) = L.T ⟨τ,a.le⟩ (state φ p (show 0 < (s:ℝ) from u)) := by
  have v : clock τ + clock s = clock s + clock (⟨τ,a.le⟩:ℝ≥0) := add_comm _ _
  unfold state
  rw [h.shifts.2,h.shifts.2,step_point,step_point]
  have e {x y : Period} {u : 0 < x 2} {t : 0 < y 2} (i : x = y) :
      point p x u = point p y t := by subst y; rfl
  exact congrArg φ (e v)

lemma after (h : Theory l L φ) (p : Label) (a : 0 < τ) (u : 0 < s) :
    ‖L.T s (state φ p a)‖ ≤ ‖state φ p (show 0 < (s:ℝ) from u)‖ := by
  rw [exchange h p a u]
  exact L.contract _ _

lemma after_delta (h : Theory l L φ) (p : Label) (a : 0 < τ) (u : 0 < s) :
    ‖L.T s (CommonTime.delta L (state φ p a))‖ ≤
      2 * ‖state φ p (show 0 < (s:ℝ) from u)‖ := by
  rw [← CommonTime.commute,CommonTime.delta]
  have m := after h p a u
  exact (norm_sub_le _ _).trans ((add_le_add m ((L.contract _ _).trans m)).trans_eq
    (two_mul _).symm)

def High (L : CommonTime.Flow V) :=
  ∀ s : ℝ≥0, 0 < s → ∀ ε : ℝ, 0 < ε →
    ∃ x : V, CommonTime.excited L x ∧ ‖x‖ = 1 ∧ ‖L.T s x‖ < ε

#print axioms point_norm
#print axioms exchange
#print axioms after
#print axioms after_delta

end YMCS.Marked.InfiniteBox.FiniteRead.Fusion
