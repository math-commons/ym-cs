import HorizonDifference

/-!
# A finite-dimensional spatial orbit cannot support a moving stationary vector
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.InfiniteBox.Space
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

open Elementary
variable {f : ℕ → ℝ} {ν B : ℝ} {w₀ : StateWord} {j₀ : ℕ}

variable {X₁ X₂ : StateWord} {U : Period → E →L[ℂ] E} {w₁ w₂ : E}

variable {J : Submodule ℂ E}

theorem subseq (h : Action φ U) (a : Realizes l φ) [FiniteDimensional ℂ J]
    (x : E) (k : Axis) (e : ∀ n : ℕ, U (axis k n) x ∈ J) :
    ∃ (z : E) (f : ℕ → ℕ), StrictMono f ∧
      Tendsto (fun n => U (axis k (f n)) x) atTop (𝓝 z) := by
  let y : ℕ → J := fun n => ⟨_,e n⟩
  have b (n) : y n ∈ Metric.closedBall (0:J) ‖x‖ := by
    rw [Metric.mem_closedBall,dist_zero_right]
    exact (h.norm a (axis k n) x).le
  obtain ⟨z,_,f,i,t⟩ := (isCompact_closedBall (0:J) ‖x‖).tendsto_subseq b
  exact ⟨z,f,i,(continuous_subtype_val.tendsto z).comp t⟩

variable [CompleteSpace E]

omit [CompleteSpace E] in
lemma vanishing_orbit (h : Action φ U) (a : Realizes l φ)
    (e : ∀ y, Tendsto (fun t => ⟪φ y,U (axis k t) w₁⟫_ℂ) atTop (𝓝 0))
    {f : ℕ → ℕ} (i : StrictMono f)
    (p : Tendsto (fun n => U (axis k (f n)) w₁) atTop (𝓝 w₂)) : w₁ = 0 := by
  have u : Tendsto (fun n : ℕ => (f n:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp i.tendsto_atTop
  have z : w₂ = 0 := word_unique a fun y =>
    tendsto_nhds_unique ((tendsto_const_nhds (x:=φ y)).inner p (𝕜:=ℂ)) ((e y).comp u)
  subst w₂
  have y := p.norm
  simp only [h.norm a,norm_zero] at y
  exact norm_eq_zero.mp (tendsto_nhds_unique tendsto_const_nhds y)

theorem fixed_axis (s : Scalar l r) (h : Action φ U) (g : Theory l A φ)
    (v : 0 < μ) (q : Gap A μ) (i : k ≠ 2) (x : E) (p : invariant A x) (b : ℝ) :
    U (axis k b) x = x := by
  haveI := (g.vacuum_dimension s).1
  have z : invariant A (U (axis k b) x - x) := fun t => by
    rw [map_sub,h.fixed g _ p t,p t]
  obtain ⟨y,f,a,d⟩ := subseq (J:=fixedSpace A) h g.products _ k
    (fun n => (fixed_iff _).mpr (h.fixed g _ z))
  exact sub_eq_zero.mp (vanishing_orbit h g.products (fun y => weak_difference h g v q i x y b) a d)

#print axioms subseq
#print axioms vanishing_orbit
#print axioms fixed_axis

end YMCS.Marked.InfiniteBox.Space
