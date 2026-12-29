import FusionFreePlane
import EnergyUnbounded

/-!
# Two readings on any fixed cube suffice for a surviving plane field
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical
namespace YMCS.Marked.InfiniteBox.FiniteRead.Fusion.Free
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

variable {a b c d : Span}

variable {z : ℂ}

theorem FreeLocal.plane (h : FreeLocal U l c A D z) (s : Scalar l r) :
    Tendsto (fun i => (D i:ℂ) * InfiniteBox.plane l (A i)) U (𝓝 z) := by
  have p := norm_pos_iff.mpr h.live
  have g := (Complex.continuous_ofReal.tendsto _).comp h.limit
  have e : (‖z‖:ℂ) ≠ 0 := by exact_mod_cast p.ne'
  have a : Tendsto (fun i => (free_normalizedScale l c A D z i:ℂ)*physical l (A i) (cube c))
      U (𝓝 (z/‖z‖)) := by
    refine (h.main.div g e).congr fun i => ?_
    simp only [Pi.div_apply,Function.comp_apply,free_normalizedScale,Complex.ofReal_div]
    ring
  have t := (h.seed.plane_complex s a).mul g
  rw [div_mul_cancel₀ _ e] at t
  refine t.congr' ?_
  filter_upwards [h.limit.eventually (lt_mem_nhds p)] with i q
  have b : (free_slack l c A D z i : ℂ) ≠ 0 := by exact_mod_cast (ne_of_gt q)
  change (free_normalizedScale l c A D z i:ℂ)*InfiniteBox.plane l (A i)*(free_slack l c A D z i:ℂ) = _
  rw [free_normalizedScale,Complex.ofReal_div,mul_right_comm,div_mul_cancel₀ _ b]

theorem FreeLocal.diverges (h : FreeLocal U l c A D z) (s : Scalar l r) :
    Tendsto (fun i => ‖InfiniteBox.plane l (A i)‖) U atTop := by
  have p := norm_pos_iff.mpr h.live
  refine tendsto_atTop.2 fun B => ?_
  have e := h.small.mul_const B
  rw [zero_mul] at e
  filter_upwards [h.room,e.eventually_lt (h.plane s).norm p] with i q t
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos q.2.2] at t
  exact (lt_of_mul_lt_mul_left t q.2.2.le).le


theorem FreeLocal.active [U.NeBot] (h : FreeLocal U l c A D z) (s : Scalar l r) :
    Survives l := by
  by_contra v
  have e : Elementary.Constant l := (Elementary.constant_iff s).mpr v
  let M := fun p : Fin m → Label => ‖InfiniteBox.plane l ⟨p,Elementary.row m⟩‖
  obtain ⟨i,⟨y,_⟩,j⟩ := (h.room.and ((h.diverges s).eventually
    (eventually_gt_atTop (∑ p : Fin m → Label, M p)))).exists
  have a := e.equal (A i).labels y.1 (Elementary.row_inj m)
  exact j.not_ge ((congrArg norm a).le.trans
    (single_le_sum (f:=M) (fun _ _ => norm_nonneg _) (mem_univ _)))

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
variable {φ : StateWord → V} {L : CommonTime.Flow V}

theorem FreeLocal.high [U.NeBot] [CompleteSpace V] (h : FreeLocal U l c A D z) (s : Scalar l r)
    (g : Theory l L φ) : High L :=
  (Doubling.high_iff s g).mpr (h.active s)

#print axioms FreeLocal.plane
#print axioms FreeLocal.diverges
#print axioms FreeLocal.active
#print axioms FreeLocal.high

end YMCS.Marked.InfiniteBox.FiniteRead.Fusion.Free
