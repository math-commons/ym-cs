import LoopStepFrequencyScale
/-!
# Combining multiplicities at distinct momenta to count states
-/
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Filter Finset
open scoped Classical Topology ComplexConjugate
namespace YMCS.Torus.WilsonLoop.Time
open LatticePaths Vacuum
variable {N : Shape}
open Bridge YMCS.Marked.FiniteLevel.FiveBox SiteCut
open scoped ComplexOrder
open YMCS.Marked

namespace Step
open Reference Vacuum.Forest

namespace Frequency.Bands
open scoped ComplexInnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] (A : Bands H)

/-- A linear lower bound on the number of independent states holds
eventually for *each* prescribed constant, allowing an infinite-dimensional
energy window. -/
theorem superlinear {a b : ℝ} (ha : 0 < a) (hb : a < b) (C : ℝ) :
    ∀ᶠ R : ℝ in atTop, ∃ (q m : ℕ) (f : Fin q × Fin m → H),
      C * R ≤ (Fintype.card (Fin q × Fin m) : ℝ) ∧
        (∀ i, f i ∈ A.window (a*R) (b*R)) ∧ LinearIndependent ℂ f := by
  obtain ⟨u,v,c,d,hu,uv,hc,cd,ac,db⟩ := parameters ha hb
  obtain ⟨m,p⟩ := packing hc cd C
  obtain ⟨n₀,hm⟩ := eventually_atTop.1 (A.multiplicity m hu uv)
  filter_upwards [p n₀,eventually_ge_atTop (0 : ℝ)] with R hr rp
  obtain ⟨q,n,inj,cc,g⟩ := hr
  choose f h fperp using fun i => hm (n i) (g i).1
  let F : Fin q × Fin m → H := fun i => f i.1 i.2
  refine ⟨q,m,F,?_,?_,?_⟩
  · simpa only [Fintype.card_prod,Fintype.card_fin,Nat.cast_mul] using cc
  · have up : 0 < u := (by positivity : 0 < 2 * Real.pi).trans hu
    intro i
    refine A.mono ?_ ?_ (h i.1 i.2).2.1
    · exact (mul_le_mul_of_nonneg_right ac.le rp).trans (by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (g i.1).2.1.le up.le)
    · refine le_trans ?_ (mul_le_mul_of_nonneg_right db.le rp)
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (g i.1).2.2 (up.trans uv).le
  · refine linearIndependent_of_ne_zero_of_inner_eq_zero
      (fun i => (h i.1 i.2).2.2) ?_
    rintro ⟨i,k⟩ ⟨j,l⟩ ne
    by_cases e : i = j
    · subst j
      exact fperp i (fun he => ne (Prod.ext rfl he))
    · exact A.orthogonal (inj.ne e) (h i k).1 (h j l).1

end Frequency.Bands

end Step

#print axioms Step.Frequency.Bands.superlinear

end YMCS.Torus.WilsonLoop.Time
