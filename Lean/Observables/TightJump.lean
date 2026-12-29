import TightSeed

/-!
# Saturation of the reflected pair on any larger cube
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical
namespace YMCS.Marked.InfiniteBox.FiniteRead.Fusion.Strong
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
variable {a b c d : Span}

lemma pair_change (h : FreeSeed U l A c D) (f : Replicas.Profile l Z₀)
    (v : c.size < d.size) (m₀ : FreeSharp U l A d d c D {base})
    (p₀ : FreeSharp U l A d d c D mirror) : FreeSharp U l A d d d D mirror := by
  obtain ⟨J,_,k⟩ := finite_toll f d d v
  have low := m₀.transport f base_front v h.rooms p₀
  unfold FreeSharp at *
  have t := low.pow 2
  have b := (m₀.add ((p₀.sub (m₀.pow 2)).const_mul (J^8)).sqrt).pow 2
  rw [one_pow] at t
  rw [one_pow,sub_self,mul_zero,sqrt_zero,add_zero,one_pow] at b
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' t b
    (eventually_curry_iff.mpr ?_) (eventually_curry_iff.mpr ?_)
  · filter_upwards [h.rooms] with i g
    filter_upwards [(g.mono v.le).safe] with w s
    exact free_relative_square base_front s l d d (D i)
  filter_upwards [h.ready] with i g
  filter_upwards [g.2.1.safe,(g.2.1.mono v.le).safe,pad_eq v,k] with w s p e₀ j
  exact grow_pair s p e₀ g.2.2.1.le j

theorem jump (h : FreeSeed U l A c D) (f : Replicas.Profile l Z₀)
    (v : c.size < d.size) : FreeSharp U l A d d d D mirror := by
  have h₁ := h.spin_seed.board.step (E:=fun x => x 1 = false) f v h.spin_seed.rooms
    (fun _ k => ⟨k,trivial,trivial⟩)
  have h₂ := h₁.step (E:=fun x => x 0 = false ∧ x 1 = false) f v
    h.spin_seed.spin_seed.rooms (fun _ k => ⟨k.2,k.1,k.1⟩)
  rw [show spin ∘ spin ∘ spin ∘ A = A by funext i; exact spin_three _] at h₂
  refine pair_change h f v (h₂ _ Corner.base (by simp [base]))
    (h₂ _ (Corner.base.pair base_front) ?_)
  simp [mirror,Board.join,Board.flip,base]

#print axioms pair_change
#print axioms jump

end YMCS.Marked.InfiniteBox.FiniteRead.Fusion.Strong
