import FusionNormalize

/-!
# Transfer a local fusion law and detect a nonstationary state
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

variable {z : ℂ} {B : ι → ℝ}

theorem Local.plane (h : Local U l n A D z) (s : Scalar l r) (o : 0 < n) :
    Tendsto (fun i => (D i:ℂ) * InfiniteBox.plane l (A i)) U (𝓝 z) := by
  have p := norm_pos_iff.mpr h.live
  have g := (Complex.continuous_ofReal.tendsto _).comp h.limit
  have e : (‖z‖:ℂ) ≠ 0 := by exact_mod_cast p.ne'
  have a : Tendsto (fun i => (normalizedScale l n A D z i:ℂ)*view l (A i) n n n)
      U (𝓝 (z/‖z‖)) := by
    refine (h.main.div g e).congr fun i => ?_
    simp only [Pi.div_apply,Function.comp_apply,normalizedScale,Complex.ofReal_div]
    ring
  have t := (h.seed.plane_complex s o a).mul g
  rw [div_mul_cancel₀ _ e] at t
  refine t.congr' ?_
  filter_upwards [h.limit.eventually (lt_mem_nhds p)] with i q
  have b : (slack l n A D z i : ℂ) ≠ 0 := by exact_mod_cast (ne_of_gt q)
  change (normalizedScale l n A D z i:ℂ)*InfiniteBox.plane l (A i)*(slack l n A D z i:ℂ) = _
  rw [normalizedScale,Complex.ofReal_div,mul_right_comm,div_mul_cancel₀ _ b]

theorem Local.active [U.NeBot] (h : Local U l n A D z) (s : Scalar l r) (o : 0 < n)
    (p : Fin m → Label) (y : ∀ᶠ i in U, (A i).labels = p) : Survives l := by
  have v := h.small.div h.limit (norm_pos_iff.mpr h.live).ne'
  rw [zero_div] at v
  exact h.seed.active s o v p y

theorem Local.diverges (h : Local U l n A D z) (s : Scalar l r) (o : 0 < n) :
    Tendsto (fun i => ‖InfiniteBox.plane l (A i)‖) U atTop := by
  have p := norm_pos_iff.mpr h.live
  refine tendsto_atTop.2 fun B => ?_
  have e := h.small.mul_const B
  rw [zero_mul] at e
  filter_upwards [h.room,e.eventually_lt (h.plane s o).norm p] with i q t
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos q.2.2] at t
  exact (lt_of_mul_lt_mul_left t q.2.2.le).le

#print axioms Local.plane
#print axioms Local.active
#print axioms Local.diverges

end YMCS.Marked.InfiniteBox.FiniteRead.Fusion
