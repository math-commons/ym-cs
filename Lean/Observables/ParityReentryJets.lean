import ParityReentryPhase
import JetRefinePhase
/-!
# Joint limiting probes of the unmodified marks and the complex bond
-/
set_option autoImplicit false
noncomputable section
open Filter Topology Finset MeasureTheory
open scoped Classical ComplexConjugate
namespace YMCS.Torus.ParityClover.Flow
open Vacuum Vacuum.Slice Vacuum.Slice.Continuation Cells Vacuum.Comparison
open YMCS.Marked.XJ.Match.Compatible
open Vacuum.Slice.Continuation.Combined.Axial
open Vacuum.Slice.Continuation.Combined.Axial.RegularCover
open YMCS.Curvature.Jet
open YMCS.Ward.Path YMCS.HighForm.Series
open PairStep.Inherited
open YMCS.Curvature.Block
variable {s : PairStep 1} (T : CoreForm s.E s.p.t 0)
open Bare Response
variable {a : PairStep.Inherited s} (v : Resolution a)
open Sparse
variable {N : Shape}

def probeOn (f : s.InputField) (Y : Modes s.l s.M) :=
  Probe.second (fun t => f (Wilson.path (highField T Y) t))

variable (Y : Modes s.l s.M)
lemma probe_eq (f : s.InputField) : probeOn T f Y = Probe.second (s.explore T f Y) := by
  exact congrArg Probe.second (funext fun t => (congrArg f (high_path T Y t)).symm)

include v in
lemma mark_jet (j : Fin 2) :
    Tendsto (probeOn T (s.φ j) Y) (𝓝[>] 0) (𝓝 (coefficient s T (s.φ j) Y)) := by
  have h := all_directions T v.pair j (s.wp j) (contains_unit v) Y
  rw [coefficient,h.limUnder_eq]
  rw [probe_eq]
  exact h

include v in
lemma bond_jet :
    Tendsto (probeOn T (a.field 0) Y) (𝓝[>] 0)
      (𝓝 (coefficient s T (a.field 0) Y)) := by
  have h := all_directions T v.carry 0 (a.wp 0) (contains_unit v) Y
  rw [coefficient,h.limUnder_eq]
  rw [probe_eq]
  exact h

variable {d : PairStep.Split a} (q : d.Terms)

include q in
lemma variation_jet (j : Fin 2) (real : ∀ U, (d.ref.g j U).im = 0) :
    Tendsto (fun t => (probeOn T (s.φ j) Y t).im) (𝓝[>] 0)
      (𝓝 (oddPartAt s T (d.ref.δ j) Y)) := by
  have h : Tendsto (probeOn T (d.ref.δ j) Y) (𝓝[>] 0)
      (𝓝 (coefficient s T (d.ref.δ j) Y)) := by
    fin_cases j
    · exact mark_jet (s:=s.other (d.ref.small 0) (d.ref.fixed 1)) T q.left Y 0
    exact mark_jet (s:=s.other (d.ref.fixed 0) (d.ref.small 1)) T q.right Y 1
  apply ((Complex.continuous_im.tendsto _).comp h).congr
  intro t
  apply Probe.same_second
  intro r
  simp only [PairStep.ReferencePair.δ,Complex.sub_im,real,sub_zero]

include q in
theorem full_bond_jet
    (u : ∀ᶠ U in 𝓝 1, d.prior U = ((a.field 0 U).re:ℂ)) :
    Tendsto (probeOn T (a.field 0) Y) (𝓝[>] 0)
      (𝓝 ((evenPart s T d.prior Y:ℂ) +
        (oddPartAt s T (fun U => a.field 0 U - d.prior U) Y:ℂ)*Complex.I)) := by
  let f := a.field 0
  let g := fun U => f U - d.prior U
  have b := bond_jet T q.realMean Y
  have c := bond_jet T q.differenceMean Y
  have w := b.add c
  have e : Tendsto (probeOn T f Y) (𝓝[>] 0)
      (𝓝 (coefficient s T d.prior Y + coefficient s T g Y)) := by
    apply w.congr
    intro t
    change probeOn T d.prior Y t + probeOn T g Y t = _
    rw [show probeOn T g Y t = probeOn T f Y t - probeOn T d.prior Y t from
      (Probe.second_sub (f:=fun z => f (Wilson.path (highField T Y) z))
        (g:=fun z => d.prior (Wilson.path (highField T Y) z))).symm,add_sub_cancel]
  have a₀ : (fun r => d.prior (Wilson.path (highField T Y) r)) =ᶠ[𝓝 0]
      (fun r => ((f (Wilson.path (highField T Y) r)).re:ℂ)) :=
    (identity_limit (Clover.path_tangent (highField T Y))).eventually u
  have a₁ := (Carry.probe_germ a₀).filter_mono (nhdsGT_le_nhdsNE 0)
  have r₀ : Tendsto (probeOn T d.prior Y) (𝓝[>] 0)
      (𝓝 (((coefficient s T d.prior Y + coefficient s T g Y).re:ℝ):ℂ)) := by
    apply ((Complex.continuous_ofReal.tendsto _).comp
      ((Complex.continuous_re.tendsto _).comp e)).congr'
    filter_upwards [a₁] with t h
    exact (Carry.symmetric_second (fun r => f (Wilson.path (highField T Y) r)) t).symm.trans h.symm
  have r₁ : coefficient s T d.prior Y =
      (((coefficient s T d.prior Y + coefficient s T g Y).re:ℝ):ℂ) :=
    tendsto_nhds_unique b r₀
  have r₂ := congrArg Complex.re r₁
  have r₃ := congrArg Complex.im r₁
  simp only [Complex.ofReal_re,Complex.ofReal_im,Complex.add_re] at r₂ r₃
  convert e using 2
  change ((coefficient s T d.prior Y).re:ℂ) + ((coefficient s T g Y).im:ℂ)*Complex.I = _
  apply Complex.ext <;> simp [r₃]
  linarith

#print axioms variation_jet
#print axioms full_bond_jet
end YMCS.Torus.ParityClover.Flow
end
