import ResolvedObserve
/-!
# Actual fixed-resolution Wilson products and infinite connected rank at every integer level
-/
set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical ComplexConjugate
namespace YMCS.Resolved

open YMCS.Torus YMCS.Torus.Vacuum MeasureTheory Filter Real
open scoped Topology
variable {N : Shape}

open Polynomial
variable {f : Field N → ℝ} {d : Field N → ℂ} {P Q : ℂ[X]} {C₀ : ℝ}

open YMCS.Torus.Vacuum.Slice.Continuation.Combined.Axial.RegularCover
open YMCS.Torus.WilsonLoop.Time.Step
variable {l : ℕ+} {k : ℤ} {τ F V : ℝ}


def loops {ι : Type} (s : Finset ι) (H : ι → Field N → SU) (P : ι → ℂ[X]) (U : Field N) :=
  ∏ i ∈ s, value (fun V => scalar (H i V)) (P i) U

theorem products (b : Canonical.Family l τ k V) (i : 0 < F) (w : Forest.count N ≤ V*F^3)
    {ι : Type} (s : Finset ι) (H : ι → Field N → SU) (m : ∀ i, Continuous (H i))
    (P : ι → ℂ[X]) :
    Tendsto (fun n => (observed l τ k n F N).normalizedProbe (loops s H P)) atTop
      (𝓝 (∫ U, loops s H P U * limitValue l τ k N F U ∂prior N)) := by
  have a : Continuous (loops s H P) :=
    continuous_finsetProd _ fun j _ => value_cont (scalar_cont.comp (m j)) (P j)
  obtain ⟨U,_,v⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty a.norm.continuousOn
  exact ((b N).2 F i w).2.2 _ a.measurable ⟨_,fun x => v (Set.mem_univ x)⟩

theorem volume (h : 0 < τ) :
    ∃ L : ℝ, ∀ l : ℕ+, Odd l.val → 32 ≤ l.val → L < l.val →
      ∀ k : ℤ, ∃ V : ℝ, 0 < V ∧ Canonical.Family l τ k V ∧
        ∀ (N : Shape) (F : ℝ), 0 < F → Forest.count N ≤ V*F^3 →
          (∀ H : Field N → SU, Continuous H → ∀ e, free H e →
            Correlators l τ k F (fun U => scalar (H U))) ∧
          ∀ x : Site N, ∀ i j : Axis, i ≠ j → 1 < (N j).val →
            Correlators l τ k F (plaquette x i j) := by
  obtain ⟨L,p⟩ := Canonical.volume_observation h
  refine ⟨L,?_⟩
  intro l a b c k
  obtain ⟨V,x,g⟩ := p l a b c k
  refine ⟨V,x,g,?_⟩
  intro N F u w
  exact ⟨fun H m _ v => observe g u w (scalar_cont.comp m) (no_atom v m.measurable),
    fun y _ _ i j => observe g u w (scalar_cont.comp (face_continuous _ _ _)) (diffuse y i j)⟩

#print axioms products
#print axioms volume

end YMCS.Resolved
