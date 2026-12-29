import MultipleWeak

/-!
# Norm convergence of the stationary part of a distant product
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.InfiniteBox.Multiples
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
    {T R : Finset Vertex} {w : Mesh 1} {p : Fin m → Label} {sites : Fin m → Site N}
variable {P : Plan m}
variable {L : Period} {F : Fin n → Vertex × Fin m}
open ThermalBound (Scalar)
open Five.Exterior
variable {μ C : ℝ}
variable {G : Mesh 1 → Mesh 1}
variable {X : Coordinates m}
variable {D : Plan n} {Y : Coordinates n}

open Space
open scoped NNReal InnerProductSpace
open CommonTime (excited invariant Active Gap)
open Five.Exterior.LimitRank (Fast pref)
variable {F₀ : Period → ℝ} {z : ℝ}
  {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {φ : StateWord → E} {A : CommonTime.Flow E}

variable {ι : Type} [Fintype ι] {x y : StateWord}

open CrossTrace (Grid Tests Probe Cross earlyPart latePart duo prob)
variable {u v w₀ : ℕ} {β : ℝ}
variable {W Z : Fin m → StateWord} {M : Grid m}

open FourStrip
open SpectralPair (Approx Essential)
variable {x' y' z' q : StateWord} {t₀ : ℝ≥0}
variable [CompleteSpace E]
variable {X₁ X₂ Y₁ Y₂ : Packet}
variable {R₀ : E →L[ℂ] E →L[ℂ] E} {b₀ a₀ v₀ : E}

lemma projected_limit [FiniteDimensional ℂ (fixedSpace A)]
    {f : ℝ → E} {y : E} (h : ∀ x, Tendsto (fun L => ⟪x,f L⟫_ℂ) atTop (𝓝 ⟪x,y⟫_ℂ)) :
    Tendsto (fun L => vacuumPart A (f L)) atTop (𝓝 (vacuumPart A y)) := by
  let B := stdOrthonormalBasis ℂ (fixedSpace A)
  let P : E → fixedSpace A := fun x => ⟨vacuumPart A x,(fixed_iff _).mpr (vac_fixed _ _)⟩
  have eq (v : fixedSpace A) (z : E) : ⟪v,P z⟫_ℂ = ⟪(v:E),z⟫_ℂ := by
    have u := vac_rest A z (v:E) ((fixed_iff _).mp v.property)
    rw [_root_.inner_sub_right] at u
    exact (sub_eq_zero.mp u).symm
  have i (v : fixedSpace A) : Tendsto (fun L => ⟪v,P (f L)⟫_ℂ • v)
      atTop (𝓝 (⟪v,P y⟫_ℂ • v)) := by
    simp only [eq]
    exact (h _).smul tendsto_const_nhds
  have t := tendsto_finsetSum univ (fun j _ => i (B j))
  simp only [B.sum_repr'] at t
  exact (continuous_subtype_val.tendsto (P y)).comp t

lemma Represents.projection (e : Represents A φ R₀) (p : Scalar l r) (g : Theory l A φ)
    (b x : E) : vacuumPart A (R₀ b x) = R₀ b (vacuumPart A x) := by
  obtain ⟨_,_,v,q⟩ := scalar_gap p
  have t := (R₀ b).continuous.continuousAt.tendsto.comp (time_limit v (q g) 0 x)
  exact tendsto_nhds_unique ((time_limit v (q g) 0 (R₀ b x)).congr
    (fun _ => e.commutes g b _ x)) t

theorem product (p : Scalar l r) (g : Theory l A φ) (e : Represents A φ R₀)
    (u v : Packet) :
    Tendsto (fun L => vacuumPart A (run φ (far L u v))) atTop
      (𝓝 (R₀ (vacuumPart A (run φ u)) (vacuumPart A (run φ v)))) := by
  haveI := (FourStrip.dimension p g).1
  rw [← e.projection p g]
  exact projected_limit (weak p g e u v)

#print axioms projected_limit
#print axioms Represents.projection
#print axioms product

end YMCS.Marked.InfiniteBox.Multiples
