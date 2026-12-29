import ElementaryReturns

/-!
# A finite invariant space forces stationarity around a cyclic orbit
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

lemma recurrent_bound [FiniteDimensional ℂ E] (z : ℕ → E) {B : ℝ}
    (h : ∀ i, ‖z i‖ = R₀) (d : ∀ i j, i < j → ‖⟪z i,z j⟫_ℂ‖ ≤ B) :
    R₀^2 ≤ B := by
  haveI := FiniteDimensional.proper ℂ E
  obtain ⟨x,e,u,q,y⟩ := (isCompact_sphere (0:E) R₀).tendsto_subseq
    (x:=z) (fun i => by simpa [Metric.mem_sphere] using h i)
  have a := y.comp (tendsto_add_atTop_nat 1)
  have b : ‖⟪x,x⟫_ℂ‖ ≤ B :=
    le_of_tendsto (y.inner a (𝕜:=ℂ)).norm (Eventually.of_forall fun i =>
      d (u i) (u (i+1)) (q (Nat.lt_succ_self i)))
  have g : ‖x‖ = R₀ := by simpa [Metric.mem_sphere] using e
  rw [inner_self_eq_norm_sq_to_K] at b
  simpa [g] using b

theorem Still.turn [CompleteSpace E] (h : Still l p₀) (g : Theory l A φ) (s : Scalar l r) :
    Still l (backLabel p₀) := by
  haveI := (g.vacuum_dimension s).1
  let z (i : ℕ) : fixedSpace A :=
    ⟨φ (linePoint p₀ (2*i)),(fixed_iff _).mpr (h.fixed g (u:=spot (2*i) 1) one_pos)⟩
  have b (i : ℕ) : ‖z i‖ = ‖φ (onePoint p₀)‖ :=
    (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (norm_line g p₀ (2*i))
  have e (i j : ℕ) (q : i < j) :
      ‖⟪z i,z j⟫_ℂ‖ ≤ ‖A.T 1 (φ (onePoint (backLabel p₀)))‖^2 := by
    apply h.late (Y₀:=2*i) (X₀:=2*j) g s
    exact_mod_cast (by omega : 2*i+2 ≤ 2*j)
  exact (stationary g _).mp (fixed_norm A _ ((h.first_bound g s).trans (recurrent_bound z b e)))

theorem orbit_still (s : Scalar l r) (h : Still l p₀) :
    Still l (backLabel p₀) ∧ Still l (backLabel (backLabel p₀)) := by
  obtain ⟨_,_,B,n,i,c,G,ψ,g⟩ := construct s
  have y := h.turn g s
  exact ⟨y,y.turn g s⟩

#print axioms recurrent_bound
#print axioms Still.turn
#print axioms orbit_still

end YMCS.Marked.InfiniteBox.Elementary
