import RaySum

/-!
# A finite bound for the long-distance tail from one transverse increment
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.InfiniteBox.Elementary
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
    {T R : Finset Vertex} {w : Mesh 1} {p : Fin m → Label} {x : Fin m → Site N}
variable {P : Plan m}
variable {L : Period} {F : Fin n → Vertex × Fin m}
open ThermalBound (Scalar)
open Five.Exterior
variable {μ C : ℝ}
variable {G : Mesh 1 → Mesh 1}
variable {X : Coordinates m}
variable {D : Plan n} {Y : Coordinates n}

open scoped NNReal InnerProductSpace
open CommonTime (excited invariant Active Gap)
open Five.Exterior.LimitRank (Fast pref)
variable {F₀ : Period → ℝ} {z : ℝ}
  {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {φ : StateWord → E} {A : CommonTime.Flow E}

variable {p₀ : Label} {u v b₀ d₀ : Period} {i j : Fin m}
variable {V W : Locations m} {z₁ z₂ : ℝ} {t₀ t₁ : ℝ≥0} {k : Axis}
variable {p₁ : Label} {X₀ Y₀ τ R₀ : ℝ} {α : ℝ≥0}
variable {b₁ b₂ : Bool} {x₁ x₂ t₂ t₃ t₄ : ℝ}

theorem Twist.finite (w : Twist l p₀ b₁ p₁ b₂) (g : Theory l A φ)
    (a : 0 < t₂) (d : 0 < t₃) (p : 1 < n) :
    ray l p₀ (n*t₂) - (ray l p₀ t₂ - overlap l p₀ b₁ t₃ t₂) ≤
      ray l p₁ t₃ / ((n:ℝ)-1) := by
  let v (i : ℕ) := φ (seated p₁ b₂ (i*t₂) d)
  refine finite_gram v (fun i => (ray_eq g p₁ b₂ _ d).symm) p ?_
  intro i j ij jn
  have b : t₂ ≤ j*t₂-i*t₂ := by
    have e : (i:ℝ)+1 ≤ j := by exact_mod_cast ij
    linarith only [mul_le_mul_of_nonneg_right e a.le]
  have c : j*t₂-i*t₂ ≤ n*t₂ := by
    have e : (j:ℝ) ≤ n := by exact_mod_cast jn.le
    exact (sub_le_self _ (by positivity)).trans (mul_le_mul_of_nonneg_right e a.le)
  unfold v
  rw [← overlap_eq g,w.swap _ _ (a.trans_le b) d]
  have y := (abs_le.mp (overlap_loss g p₀ b₁ t₃ a b)).1
  linarith only [y,ray_decreases g p₀ (a.trans_le b) c]

theorem Twist.vanish (w : Twist l p₀ b₁ p₁ b₂) (g : Theory l A φ) (s : Scalar l r) :
    Tendsto (ray l p₀) atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε e => ?_
  have a := (overlap_limit s g p₀ b₁ one_pos).eventually
    (lt_mem_nhds (show ray l p₀ 1 - ε/2 < ray l p₀ 1 by linarith))
  obtain ⟨t,b,d⟩ := (a.and self_mem_nhdsWithin).exists
  have t0 : 0 < t := d
  have z : Tendsto (fun n : ℕ => ray l p₁ t / ((n:ℝ)-1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop.2 (fun x =>
      (tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (x+1))).mono
        fun n e => by linarith))
  obtain ⟨n,c,h⟩ := ((z.eventually (gt_mem_nhds (half_pos e))).and (eventually_gt_atTop 1)).exists
  have u := w.finite g one_pos t0 h
  rw [mul_one] at u
  filter_upwards [eventually_ge_atTop (n:ℝ)] with x y
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (ray_nonneg _ _ _)]
  have v : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  exact lt_of_le_of_lt (ray_decreases g p₀ v y) (by linarith only [b,c,u])

#print axioms Twist.finite
#print axioms Twist.vanish

end YMCS.Marked.InfiniteBox.Elementary
