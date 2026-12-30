import WSignedComplement
/-! Finite sets of distinct physical frequencies remain distinct on all sufficiently fine meshes. -/
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Filter Finset
open scoped Classical Topology ComplexConjugate ComplexOrder
namespace YMCS.Torus.WilsonLoop.Profile.Quadrature.Reconstruction.Momentum
open LatticePaths Vacuum Bridge YMCS.Marked.FiniteLevel.FiveBox SiteCut YMCS.Marked
open Marked.Ball.Selection Marked.Ball.Slot.PairSum
open scoped InnerProductSpace
variable {N : Shape} {k : ℕ}
open Time.Separation
open YMCS.Torus.WilsonLoop.Marked.Ball.Slot.Signal (coupling_grows small_product)
variable {l : ℕ+} {h : ℕ+} {t θ α z : ℝ}

namespace SpectralOrder

lemma fourier_inj {m n : ℤ} (e : ∀ x : UnitAddCircle, fourier m x = fourier n x) : m = n := by
  have h : (fourier m : C(UnitAddCircle,ℂ)) = fourier n := ContinuousMap.ext e
  have v := fourierCoeff_fourier (T:=1) m
  rw [h,fourierCoeff_fourier] at v
  by_contra r
  simpa [Pi.single_apply,r] using congrFun v m

theorem wave_inj : Function.Injective wave := by
  intro m n e
  funext i
  apply fourier_inj
  intro x
  fin_cases i
  · simpa [wave] using DFunLike.congr_fun e (x,0)
  · simpa [wave] using DFunLike.congr_fun e (0,x)

variable {M : ℕ → Shape}

theorem distinct (g : RefinesSpace M) (S : Finset Index) :
    ∀ᶠ i in atTop, Set.InjOn (character (M i)) S := by
  suffices b : ∀ᶠ i in atTop, ∀ m ∈ S, ∀ n ∈ S, character (M i) m = character (M i) n → m = n from
    b.mono fun _ e _ hm _ hn => e _ hm _ hn
  refine (eventually_all_finset S).mpr fun m _ => (eventually_all_finset S).mpr fun n _ => ?_
  by_cases e : m = n
  · exact Eventually.of_forall fun _ _ => e
  have v : ∃ y : Area, wave m y ≠ wave n y := by
    by_contra! q
    exact e (wave_inj (ContinuousMap.ext q))
  obtain ⟨y,a⟩ := v
  obtain ⟨x,f⟩ := g y
  have c := ((wave m).continuous.continuousAt.tendsto.comp f).sub
    ((wave n).continuous.continuousAt.tendsto.comp f)
  filter_upwards [c.eventually_ne (sub_ne_zero.mpr a)] with i z
  intro d
  exact False.elim (z (sub_eq_zero.mpr (DFunLike.congr_fun d (x i))))

#print axioms distinct
end SpectralOrder

end YMCS.Torus.WilsonLoop.Profile.Quadrature.Reconstruction.Momentum
