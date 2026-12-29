import CloverShellLayoutReach
/-! The transverse operator estimate is uniform for any joint finite-size approach. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate
namespace YMCS.Marked.Shell
open Torus Torus.Rigid Cyclic
open Stencil Replicas
variable {N M : Shape} {β a g R : ℝ} {k : ℤ} {n : ℕ}

open scoped Classical
open Torus.Bridge.Chart
namespace Unpaired
variable {ι : Type*} {F : Filter ι} {o : ι → Mesh 1}
variable {r i : ℕ} {L : Period} {δ : ℝ}
variable {s m d b j : ℕ} {B C D t u v : ℝ} {f : Probe}
variable {P : Probe → ℕ → ℝ → Prop}
variable (S T A E : Arm (id : Mesh 1 → Mesh 1) (approach thermalNode L))

theorem strip_moving (k : ℤ) (p : 0 < δ) (a : 16*δ < A.size) (b : 16*δ < E.size) :
    ∃ B : ℝ, ∀ᶠ q : Mesh 1 in approach thermalNode L,
      stripCap (beta 1 q.a) k (blocks δ q) (A.len q) (E.len q) B := by
  let U := commonArm 7 L p
  obtain ⟨M,m,h⟩ := bound_arm A U U U k
  obtain ⟨N,n,y⟩ := bound_arm E U A U k
  obtain ⟨R,r,w⟩ := bound_arm (commonArm 0 L p) U A E k
  obtain ⟨C,_,v⟩ := cube_tilts 0
  refine ⟨512*tariff k+8*C+1+(3*(M+N+R)+1),?_⟩
  filter_upwards [shorter_arm A p a,shorter_arm E p b,h,y,w,log_fit (r:=id) (spacing L) p,
    (large_beta (r:=id) (spacing L)).eventually v] with q x z e f g l t
  have u := blocks_pos δ q
  rw [zero_arm] at g
  exact interval_cost (beta_pos q) k u x z (by positivity) (t _ (by positivity)).1 l
    ((le_abs_self _).trans (e.trans (by linarith)))
    ((le_abs_self _).trans (f.trans (by linarith)))
    ((le_abs_self _).trans (g.trans (by linarith)))

theorem ramp_moving (k : ℤ) :
    ∃ C : ℝ, ∀ᶠ q : Mesh 1 in approach thermalNode L,
      RampCap (beta 1 q.a) k (dim (S.len q) (A.len q) (E.len q)) C := by
  obtain ⟨C,_,v⟩ := band_rate k (rect_pos S A E)
  exact ⟨C,(rect_limit S A E (spacing L)).eventually v⟩

end Unpaired

end YMCS.Marked.Shell
end
