import LevelAnalytic
set_option autoImplicit false
open Finset Filter Real
open scoped Topology Classical
namespace YMCS.Torus.ShortTrace
noncomputable section

variable {p q u v t x y r : ℝ} {i j m n : ℕ} {f g : ℝ → ℝ} {X Y : ℕ → ℝ}

lemma HeatList.short (h : HeatList f X) (b : HeatList g Y) {S : Set ℝ}
    (e : 0 < x) (u : x ∈ closure (S \ {x}))
    (a : ∀ t ∈ S, 0 < t ∧ f t = g t) (p : 0 < t) : f t = g t := by
  have v : (x:ℂ) ∈ closure ({z | continuation X z = continuation Y z} \ {(x:ℂ)}) := by
    apply closure_mono (s := Complex.ofReal '' (S \ {x})) ?_
    · exact image_closure_subset_closure_image Complex.continuous_ofReal ⟨_,u,rfl⟩
    rintro _ ⟨z,⟨k,l⟩,rfl⟩
    have w := a z k
    refine ⟨?_,fun i => l (Complex.ofReal_injective i)⟩
    change continuation X z = continuation Y z
    rw [h.read w.1,b.read w.1,w.2]
  have z := h.analytic.eqOn_of_preconnected_of_mem_closure b.analytic
    (convex_halfSpace_re_gt 0).isPreconnected (show (x:ℂ) ∈ rightPlane from e) v
    (show (t:ℂ) ∈ rightPlane from p)
  rw [h.read p,b.read p] at z
  exact Real.exp_injective (Complex.ofReal_injective z)

end
end YMCS.Torus.ShortTrace
