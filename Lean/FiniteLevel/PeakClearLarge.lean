import PeakClearSaving
/-!
# A quadratic volume bound above unit radius under local stability
-/
set_option autoImplicit false
noncomputable section
open Finset Matrix
open scoped Classical RealInnerProductSpace Matrix.Norms.L2Operator
namespace YMCS.Peak.Lattice
open YMCS.Torus YMCS.Torus.Vacuum YMCS.Torus.Vacuum.Colour YMCS.Peak.Shift
open YMCS.Torus.Prediction
variable {M : Shape} {U : Field M} {o x y : Site M} {i j : Axis} {g f : SU}
variable {h t s r a b c l K G L R m q : ℝ} {n N : ℕ}
variable {u v w z : Colour.Triple} {X Y A B : Block}
variable {F : Axis → Uniform M} {V : Axis → Sections M}
variable {P : (Axis → Uniform M) →ₗ[ℝ] (Axis → Uniform M)} {paths : Axis → List (Tap Axis)}
variable {D E H B₀ : Axis → Uniform M} {δ : ℝ}
variable {J d : ℝ} {W : Field M} {A₀ : Field M → ℝ}
variable {χ : Site M → ℝ} {Y₀ : Field M}

theorem large_growth (hk : 0 ≤ K) (hb : 0 < b) (hq : 0 < q)
    (hh : 0 < h) (hs : h ≤ 1) (sm : b*h ≤ 1) (fee : 2*J*h ≤ 1)
    (cap : Cap U h) (link : LinkCap U h b)
    (f : Coefficients P h K) (sy : SymmetricForm P h)
    (floor₀ : LocalFloor o h L (4*b) (fadeCost b) q A₀)
    (stable : Holds o h L (4*b) (fadeCost b) U A₀)
    (at₀ : Compares P o h L (4*b) (fadeCost b) J 1 A₀)
    (atU : Compares P o h L (4*b) (fadeCost b) J U A₀)
    (hz : 1 ≤ s) (fit : 17*s ≤ L) (low : h*s ≤ 1) (i : Axis) :
    h^3*mass (radius h o) s (dual U h i) ≤ (2*(surfaceCost K (fadeCost b)+2)/q)*s^2 := by
  obtain ⟨R,core,outer,sz⟩ := surface o hh hs hz
  obtain ⟨Y,W,copy,clear,p⟩ := copies o R cap link hh hs hb sm
  have h₀ := fadeCost_one hb
  have hc := zero_le_one.trans h₀
  have v := p.split f sy hh hs (by linarith) hk hc outer sz low
    (fun j => (cap.dual_le hh j).trans h₀) (cap_dual _ hh copy.faces hc)
    (cap_dual _ hh clear.faces hc)
  have b₀ := saving hh hs hz fee floor₀ stable
    (copy.relax hh (outer.trans fit) le_rfl le_rfl)
    (clear.relax hh (outer.trans fit) le_rfl le_rfl) at₀ atU v
  rw [div_mul_eq_mul_div,le_div_iff₀ hq]
  apply le_of_mul_le_mul_left _ hh
  linarith only [b₀,mul_le_mul_of_nonneg_left (p.wilson hh core i) hq.le]

#print axioms large_growth

end YMCS.Peak.Lattice
