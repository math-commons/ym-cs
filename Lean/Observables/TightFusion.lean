import TightVector

/-!
# Strong fusion in the plane Hilbert space from only the two fixed-cube measurements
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
variable {a b c d : ℕ}
open BoxControl (small quoted)
open LimitRank (Fast pref)
variable {μ : ℝ} {E : ℕ → ℝ}

variable {c₀ : Span} {B : ℝ}
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
variable {L : CommonTime.Flow V} {φ : StateWord → V} {z : ℂ}

theorem fusion (h : FreeLocal U l c₀ A D z) (s : Scalar l r)
    (t : InfiniteBox.Theory l L φ) :
    Tendsto (fun i => (D i:ℂ) • φ (word (A i))) U (𝓝 (z • φ empty)) := by
  have p := norm_pos_iff.mpr h.live
  have g := (Complex.continuous_ofReal.tendsto _).comp h.limit
  have e : (‖z‖:ℂ) ≠ 0 := by exact_mod_cast p.ne'
  have a : Tendsto (fun i => (free_normalizedScale l c₀ A D z i:ℂ)*physical l (A i) (cube c₀))
      U (𝓝 (z/‖z‖)) := by
    refine (h.main.div g e).congr fun i => ?_
    simp only [Pi.div_apply,Function.comp_apply,free_normalizedScale,Complex.ofReal_div]
    ring
  have k : ‖z/(‖z‖:ℂ)‖ = 1 := by
    rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos p,div_self p.ne']
  have y := g.smul (unit_limit h.seed s t k a)
  rw [smul_smul,mul_div_cancel₀ _ e] at y
  refine y.congr' ?_
  filter_upwards [h.limit.eventually (lt_mem_nhds p)] with i q
  have b : (free_slack l c₀ A D z i : ℂ) ≠ 0 := by exact_mod_cast (ne_of_gt q)
  simp only [Function.comp_apply,free_normalizedScale,Complex.ofReal_div,smul_smul,mul_div_cancel₀ _ b]

theorem tested (h : FreeLocal U l c₀ A D z) (s : Scalar l r)
    (t : InfiniteBox.Theory l L φ) (x : V) :
    Tendsto (fun i => (D i:ℂ) * ⟪x,φ (word (A i))⟫_ℂ) U (𝓝 (z * ⟪x,φ empty⟫_ℂ)) := by
  simpa only [inner_smul_right] using
    ((tendsto_const_nhds (x:=x)).inner (fusion h s t) (𝕜:=ℂ))

#print axioms fusion
#print axioms tested

end YMCS.Marked.InfiniteBox.FiniteRead.Fusion.Strong
