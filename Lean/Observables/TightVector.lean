import TightScale

/-!
# Convergence to the vacuum vector from a saturated normalized reading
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

lemma unit_vector {f : ι → V} {x : V} (g : ‖x‖ = 1) (p : ‖z‖ = 1)
    (a : Tendsto (fun i => ⟪x,f i⟫_ℂ) U (𝓝 z))
    (b : ∀ C : ℝ, 1 < C → ∀ᶠ i in U, ‖f i‖^2 ≤ C) :
    Tendsto f U (𝓝 (z • x)) := by
  have v := ((Complex.continuous_re.tendsto _).comp (a.const_mul (conj z))).const_mul 2
  rw [mul_comm (conj z),Complex.mul_conj,Complex.normSq_eq_norm_sq,p,
    one_pow,Complex.ofReal_one,Complex.one_re,mul_one] at v
  refine Metric.tendsto_nhds.mpr fun ε e => ?_
  have y : 0 < ε^2 := by positivity
  filter_upwards [v.eventually (lt_mem_nhds (by linarith : 2-ε^2/2 < 2)),
    b (1+ε^2/2) (by linarith)] with i m u
  rw [dist_comm,dist_eq_norm]
  apply lt_of_pow_lt_pow_left₀ 2 e.le
  rw [norm_sub_sq (𝕜:=ℂ),norm_smul,g,p,one_mul,one_pow,inner_smul_left]
  change 2-ε^2/2 < 2 * (conj z * ⟪x,f i⟫_ℂ).re at m
  change 1 - 2 * (conj z * ⟪x,f i⟫_ℂ).re + ‖f i‖^2 < _
  linarith

def word (P : Plan m) : StateWord := if a : Upper P then ⟨m,P,a⟩ else empty

theorem unit_limit (h : FreeSeed U l A c₀ D) (s : Scalar l r) (t : InfiniteBox.Theory l L φ)
    (p : ‖z‖ = 1)
    (a : Tendsto (fun i => (D i:ℂ) * physical l (A i) (cube c₀)) U (𝓝 z)) :
    Tendsto (fun i => (D i:ℂ) • φ (word (A i))) U (𝓝 (z • φ empty)) := by
  refine unit_vector t.vacuum.1 p ((h.plane_complex s a).congr' ?_) ?_
  · filter_upwards [h.ready] with i e
    rw [word,dif_pos (upper e.1),inner_smul_right,t.products.inner,Cylinder.plane_mean]
  intro C k
  filter_upwards [normalized h s k,h.ready] with i v e
  rw [norm_smul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs]
  have y : ‖φ (word (A i))‖^2 = ‖InfiniteBox.gram l (A i) (A i)‖ := by
    rw [word,dif_pos (upper e.1)]
    let x : StateWord := ⟨m,A i,upper e.1⟩
    change _ = ‖kernel l x x‖
    rw [← t.products.inner,inner_self_eq_norm_sq_to_K]
    simp [x]
  rw [y]
  exact v

#print axioms unit_vector
#print axioms unit_limit

end YMCS.Marked.InfiniteBox.FiniteRead.Fusion.Strong
