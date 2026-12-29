import WilsonSpaceTailRead
/-!
# The inclusion preserves the holomorphic states and intertwines real time
-/
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Filter Finset UniformSpace
open scoped Classical Topology ComplexConjugate ComplexOrder InnerProductSpace
namespace YMCS.Torus.WilsonLoop.Profile.Quadrature.Reconstruction
open YMCS.Marked


open LatticePaths Vacuum
open YMCS.Marked.FiniteLevel.FiveBox SiteCut
open Marked.Ball.Selection Marked.Ball.Slot.PairSum
open Bridge Time

variable {N : ℕ → Shape} {b : ℕ → ℝ} {k : ℕ} {a : ℕ → ℕ}
    {t θ : ℝ} {x : ℕ → ℤ}

variable {L : ℕ → ℕ → ℕ} {F : ∀ i, ℕ → Plane.Base (N i) → ℂ}
    {p q : ℕ} {s : ℝ} {y : ℕ → ℤ}


variable {W : ℕ → ℕ → ℝ → ℂ}

variable {R : Responses} (u : TorusLimit N b k L θ R)

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {φ : Point → E} (r : Represents (shelf R) u.positive u.time φ)

variable [CompleteSpace E]

variable (m : RefinesSpace N)

variable (w : Records N b k (sidesWithPoint L) (weightsWithPoint N) W)
    {D : Type} [NormedAddCommGroup D] [InnerProductSpace ℂ D] [CompleteSpace D]
    {ψ : Point → D} {g : JointPositive W} {c : ∀ p q, ContinuousOn (W p q) (Set.Ioo 0 1)}
    (z : Represents W g c ψ)

variable {n : ℕ} {a₀ c₀ : Date}


include r w z

theorem include_state (p : ℕ) {a : ℂ} (h : a ∈ zone) :
    includeStock u r w z (state φ p a) = state ψ (2*p+1) a := by
  apply ext_inner_left ℂ
  intro y
  let J := (includeStock u r w z).toContinuousLinearMap
  have b : Set.EqOn (fun v => ⟪ContinuousLinearMap.adjoint J y,state φ p v⟫_ℂ)
      (fun v => ⟪y,state ψ (2*p+1) v⟫_ℂ) zone := by
    apply AnalyticOnNhd.eqOn_of_preconnected_of_frequently_eq (r.weak p _)
      (z.weak _ _) zone_connected zero_zone
    apply tends_position.frequently
    apply Eventually.frequently
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioo_mem_nhds
      (show (0:ℝ)<1/2 by norm_num) (show (1/2:ℝ)<1 by norm_num))] with t d
    rw [ContinuousLinearMap.adjoint_inner_left]
    exact congrArg (fun x => ⟪y,x⟫_ℂ) (include_packet u r w z p ⟨t,d⟩)
  have e := b h
  dsimp only at e
  rwa [ContinuousLinearMap.adjoint_inner_left] at e

theorem include_time (t : ℝ) (x : E) :
    includeStock u r w z (r.evolution t x) = z.evolution t (includeStock u r w z x) := by
  let J := includeStock u r w z
  have e : (fun x => J (r.evolution t x)) = fun x => z.evolution t (J x) := by
    apply Continuous.ext_on r.total (J.continuous.comp (r.evolution t).continuous)
      ((z.evolution t).continuous.comp J.continuous)
    intro y a
    dsimp only [Function.comp_apply]
    change y ∈ Submodule.span ℂ (Set.range φ) at a
    induction a using Submodule.span_induction with
    | mem y a =>
      obtain ⟨⟨p,c,h⟩,rfl⟩ := a
      dsimp only [J]
      rw [← state_value (φ:=φ) p h,r.evolve_state _ h,include_state u r w z _ (move_zone _ h _),
        include_state u r w z _ h,z.evolve_state _ h]
    | zero => simp
    | add _ _ _ _ f j => rw [map_add,map_add,map_add,map_add,f,j]
    | smul _ _ _ f => rw [map_smul,map_smul,map_smul,map_smul,f]
  exact congrFun e x

#print axioms include_state
#print axioms include_time
end YMCS.Torus.WilsonLoop.Profile.Quadrature.Reconstruction
