import ParityHighDecay
import ParityRouteTelescope
import ParityCarryPlan
/-!
# Perturbative matching of the first direct increment

All four objects use the same signed first cut, physical observations,
whitened high Hessian and retained zero field. The comparison remains
valid for every subsequent Gaussian route.
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Torus.ParityClover.Grid
open Vacuum Vacuum.Slice Vacuum.Slice.Continuation Cells Vacuum.Comparison
open YMCS.Marked YMCS.Marked.XJ.Match YMCS.Marked.XJ.Match.Compatible
open Vacuum.Slice.Continuation.Combined.Axial
open Vacuum.Slice.Continuation.Combined.Axial.RegularCover
open Compatible.Carry
variable {l : ℕ+} {τ : ℝ} {g L : ℝ}

open PairStep.Inherited YMCS.Curvature YMCS.Curvature.Scales Bare
open YMCS.Conditioned
variable (S : LadderScheme l τ 1) (m : ℕ+) (j : ℕ) (hL : 0 < L)
variable {s : PairStep 1} {z x : ℝ}
open YMCS.Curvature.Block YMCS.Curvature.Block.Matching

def state {N : Shape} (q : Fin 2 → Site N) : ResponseState (Fields N) :=
  ResponseState.start (Wilson.quadratic_poly N)
    (leading_poly (q 0) diagonal) (leading_poly (q 1) shear)

def schurValue (s : PairStep 1) (W : AtStep s) :=
  (s.β * (gap j:ℝ)^3)^2 * (state s.q).increment (Route.condition s.B W)

def stepError (z : ℝ) :=
  initialPrice S z (meshRatio l j) 2 + cutBound S m z (meshRatio l j)

theorem stepError_limit (hl : 32 ≤ l.val) (hz : 0 < z) :
    Tendsto (fun j => stepError S m j z) atTop (𝓝 0) := by
  simpa only [stepError,add_zero] using
    (initialPrice_limit S hl z 2).add (bound_limits S m hz).2

theorem actual_cut (u : started S (clusterSample m j hL g) (meshRatio l j) s)
    (k : geometry (τ:=τ) m j hL g s)
    (d : meshRatio l j = z * s.output) (hz : 0 < z)
    (hx : 1 ≤ meshRatio l j) (small : escapeBound S m z (meshRatio l j) ≤ 1)
    (v : FirstRows s) :
    ∃ W : AtStep s, W.op = (pairCore v).op ∧
      |highValue j v - schurValue j s W| ≤ cutBound S m z (meshRatio l j) := by
  have vol := owner_bound (l:=l) m j hL k
  have b := remove_cut v u.2.1 k.2.2.2.2.2 ((escape_bound S m u d hz hx vol).trans small)
  obtain ⟨W,e,h⟩ := high_schur v
  refine ⟨W,e,?_⟩
  have norm : distance L (fraction m) / (grid m j hL).a = gap j := by
    have f := ratio m j hL l
    rw [meshRatio,← div_div] at f
    exact (div_left_inj' (by positivity : (l.val:ℝ) ≠ 0)).mp f
  rw [Bare.multiplier,norm,← k.2.1,fullCumulant,unrestricted_stage v h] at b
  rw [schurValue,state,ResponseState.increment,ResponseState.raw,ResponseState.start_response]
  exact b.trans (cut_bound S m u d hz hx vol)

theorem first_schur (hl : 2 ≤ l.val) (hg : 0 < g) :
    ∀ᶠ j in atTop, onGrid S m j hL g →
      ∃ s : PairStep 1, started S (clusterSample m j hL g) (meshRatio l j) s ∧
        geometry (τ:=τ) m j hL g s ∧
        ∃ v : FirstRows s, v.Shared ∧ ∃ W : AtStep s, W.op = (pairCore v).op ∧
          |s.value.im - schurValue j s W| ≤ stepError S m j (running (L:=L) m g) := by
  have hz := run_pos m hL hg
  filter_upwards [(ratio_limit l).eventually (eventually_ge_atTop 1),
    (bound_limits S m hz).1.eventually (gt_mem_nhds zero_lt_one)] with j hx b a
  obtain ⟨s,u,k,d,v,c,_,_,p⟩ := initial_high S m j hL hl hg a
  obtain ⟨W,e,t⟩ := actual_cut S m j hL u k d hz hx b.le v
  exact ⟨s,u,k,v,c,W,e,(abs_sub_le _ _ _).trans (add_le_add p t)⟩

#print axioms stepError_limit
#print axioms actual_cut
#print axioms first_schur
end YMCS.Torus.ParityClover.Grid
end
