import RayEndpoints

/-!
# Mixed one-point states are orthogonal to the entire invariant subspace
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

lemma vertical (g : Theory l A φ) (p : Label) (a : 0 < u 2) :
    ray l p (u 2) = ‖φ (point p u a)‖^2 := by
  have b : 0 < seat false 0 (u 2) 2 := by rwa [seat_time]
  have q := same_height l p a b (seat_time _ _ _).symm 0
  simp only [response,Nat.cast_zero,← g.products.inner,← g.shifts.2,A.start,
    inner_self_eq_norm_sq_to_K,RCLike.ofReal_eq_complex_ofReal,← Complex.ofReal_pow,
    Complex.ofReal_re] at q
  rw [q]
  exact ray_eq g p false 0 a

theorem excited_of_ray (g : Theory l A φ) (z : Tendsto (ray l p₀) atTop (𝓝 0))
    (a : 0 < u 2) : excited A (φ (point p₀ u a)) := by
  have d : Tendsto (fun n : ℕ => u 2 + (n:ℝ)) atTop atTop := by
    apply tendsto_atTop.2
    intro y
    filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (y-u 2))]
      with n b
    linarith
  have e : Tendsto (fun n : ℕ => A.T n (φ (point p₀ u a))) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    have b := (z.comp d).sqrt
    rw [Real.sqrt_zero] at b
    refine b.congr fun n => ?_
    rw [g.shifts.2,step_point,Function.comp_apply]
    have q := vertical g p₀ (above a n)
    rw [Real.sqrt_eq_iff_mul_self_eq (ray_nonneg _ _ _) (norm_nonneg _),← sq,← q,
      Pi.add_apply,clock_two,NNReal.coe_natCast]
  intro y v
  have b := (tendsto_const_nhds (x:=y)).inner e (𝕜:=ℂ)
  rw [inner_zero_right] at b
  exact tendsto_nhds_unique tendsto_const_nhds (b.congr fun (n : ℕ) =>
    (A.symm n y _).symm.trans (by rw [v n]))

theorem vertical_decay (g : Theory l A φ) (z : Tendsto (ray l p₀) atTop (𝓝 0))
    (q : Gap A μ) (a : 0 < t₂) (b : t₂ ≤ t₃) :
    ray l p₀ t₃ ≤ exp (-(t₃-t₂)*μ)^2 * ray l p₀ t₂ := by
  have h : 0 < seat false 0 t₂ 2 := by rwa [seat_time]
  have e := q _ (excited_of_ray g z h) ⟨t₃-t₂,sub_nonneg.mpr b⟩
  rw [ray_eq g p₀ false 0 (a.trans_le b),ray_eq g p₀ false 0 a,
    ← seated_move g p₀ false 0 a b,← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) e _

#print axioms vertical
#print axioms excited_of_ray
#print axioms vertical_decay

end YMCS.Marked.InfiniteBox.Elementary
