import WickCosts

/-!
# A finite choice for each accuracy and a coefficient common to all selected theories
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

theorem finite_wick (s : Scalar l r) (a : WickTest I d₁ l) (e : 0 < ε) :
    ∃ E n b R, 0 < R ∧ Ready l E n b ∧ Maxwell I d₁ l n R ∧
      budget r Wick.coefficient (E n) b Wick.coefficient (Wick.root R) < ε^4 := by
  obtain ⟨E,B,f,g,w⟩ := ready s
  choose N R y z h using a
  have i : Tendsto N atTop atTop := tendsto_atTop_mono y tendsto_id
  have j : Tendsto R atTop atTop := tendsto_atTop_mono z tendsto_natCast_atTop_atTop
  obtain ⟨m,u,v,k⟩ := ((i.eventually w).and ((j.eventually (eventually_gt_atTop 0)).and
    ((combined_limit r f g i j).eventually (gt_mem_nhds (show 0 < ε^4 by positivity))))).exists
  exact ⟨E,N m,B (N m),R m,v,u,h m,k⟩

theorem wick_uniform (a : WickTest I d₁ l) (p : ∀ᶠ j in I, 0 < d₁ j)
    (z : Tendsto d₁ I (𝓝 0)) (e : 0 < ε) :
    ∀ᶠ j in I, ∀ v : 0 < d₁ j / 2, ∀ q : Fin d → ℝ, Probability q →
      dist (d₁ j ^ 6 * ‖h.single q mixed v‖^2) Wick.coefficient < ε := by
  obtain ⟨E,n,b,R,i,t,f,u⟩ := finite_wick h.scalar a e
  filter_upwards [cluster_room i t.growth.pos p z,
    (f.cost r (E n) b).eventually (gt_mem_nhds u)] with j x y
  intro v q w
  have k := control h w mixed v t x Wick.coefficient_pos.le (show 0 ≤ d₁ j ^ 6 by positivity)
  have b₀ := (power_four Wick.coefficient_pos.le (mul_nonneg
    (show 0 ≤ d₁ j ^ 6 by positivity) (sq_nonneg _))).trans k
  rw [Real.dist_eq]
  apply lt_of_pow_lt_pow_left₀ 4 e.le
  rw [Even.pow_abs (by decide : Even 4)]
  exact b₀.trans_lt y

#print axioms finite_wick
#print axioms wick_uniform

end YMCS.Marked.InfiniteBox.FiniteRead.Fusion.Strong.Eight
