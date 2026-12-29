import FacetState
/-!
# Erasing all bounded face probes from the signed integral
-/
set_option autoImplicit false
noncomputable section
open Filter Real MeasureTheory Finset
open scoped Topology Classical ComplexConjugate ComplexOrder
namespace YMCS.Marked.FiniteLevel.FiveBox.SiteCut
open Torus
variable {N : Shape} {i : Axis}

namespace Facet

namespace Tests
variable {β M : ℝ} {k : ℤ} {a : ℝ → ℝ}

lemma crude (F : Tests N) (ha : Continuous a) (s l : Pattern N) :
    F.value β k a s l ≤ ∫ U, ‖determinant k U * (weighted β true a s U:ℂ)‖ ∂prior N := by
  refine (norm_integral_le_integral_norm _).trans ?_
  have z := ((determinant_continuous k).mul (Complex.continuous_ofReal.comp
    (w_cont β true ha s))).norm
  refine integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _)
    (z.integrable_of_hasCompactSupport (.of_compactSpace _)) (ae_of_all _ fun U => ?_)
  dsimp only [body]
  rw [← mul_assoc,norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) (F.norm l U)

lemma no_sources {l : Pattern N} (w : count l = 0) : l = fun _ => false := by
  funext e
  have h : (l e).toNat ≤ count l := single_le_sum (f:=fun x => (l x).toNat)
    (fun _ _ => Nat.zero_le _) (mem_univ e)
  apply Bool.eq_false_iff.mpr
  intro p
  simp [w,p] at h

theorem remove (d : EvenBox N) (ha : Continuous a) (lo : ∀ x, 0 ≤ a x)
    (z : ∀ s : Pattern N, score β k true a s ≤ M)
    (F : Tests N) (s l : Pattern N) : F.value β k a s l ≤ M := by
  let X := Tests N × Pattern N × Pattern N
  let q := fun x : X => x.1.value β k a x.2.1 x.2.2
  let g := fun t : Pattern N => ∫ U, ‖determinant k U * (weighted β true a t U:ℂ)‖ ∂prior N
  obtain ⟨b,_,p⟩ := univ.exists_max_image g univ_nonempty
  refine Layer.remove (fun x : X => 2 * count x.2.2) q (M:=g b) ?_ ?_ ?_ (F,s,l)
  · rintro ⟨A,t,m⟩
    exact (A.crude ha t m).trans (p _ (mem_univ _))
  · rintro ⟨A,t,m⟩ h
    change 2 * count m = 0 at h
    have e := no_sources (l:=m) (by omega)
    subst m
    change A.value β k a t (fun _ => false) ≤ M
    simpa [value,integralC,body,eval,use,score,amplitude] using z t
  · rintro ⟨A,t,m⟩ h
    change 0 < 2 * count m at h
    obtain ⟨e,m₁⟩ : ∃ e, m e = true := by
      by_contra! u
      have p : m = fun _ => false := funext fun e => Bool.eq_false_iff.mpr (u e)
      simp [p,count] at h
    obtain ⟨c,w⟩ := choose_wall d e
    refine ⟨(A.both c,c.copy true false t,c.copy true true m),
      ((A.flip c).both c,c.copy true false (t ∘ c.reflectMark true),
        c.copy true true (m ∘ c.reflectMark true)),A.compare c β k t m ha lo,?_⟩
    dsimp only
    have := c.drop_count m₁ w
    omega

#print axioms crude
#print axioms no_sources
#print axioms remove
end Tests
end Facet
end YMCS.Marked.FiniteLevel.FiveBox.SiteCut
