import ParityReentryInput
/-!
# The actual previous conditional means and normalized pair

The identity subtraction in the connected field is constant
along every probing path. Its second difference vanishes.
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.XJ.Match.Compatible
open Torus Torus.Vacuum Torus.Cells Torus.Vacuum.Slice
open Torus.Vacuum.Slice.Continuation Torus.Vacuum.Comparison
open YMCS.Torus.Vacuum.Slice.Continuation.Combined.Axial
open YMCS.Torus.Vacuum.Slice.Continuation.Combined.Axial.RegularCover
open YMCS.MarkedIntegral (Bounded)
open YMCS.Ward.Path YMCS.AbsoluteSeries YMCS.AbsoluteComposition YMCS.Evaluation
open YMCS.HighForm.Series Real
open YMCS.SignedCover.TiltDisk

namespace Carry
variable {l : ℕ+} {τ : ℝ} {p : Setup l τ 1}
open Cluster PairStep PairStep.Inherited YMCS.Curvature.Scales
variable {r : Rule p} {X : Locations 2} {z ρ : ℝ} {initial : Frame r X z → Prop}
  {P : Controls} {s : Sample} {h : History 1 P z s}
open YMCS.Curvature.Block YMCS.Curvature.Block.Matching
open Torus.ParityClover.Bare
local notation "Roll" => YMCS.Curvature.Block.Route
open Torus.Prediction
open Torus.Vacuum.Slice.ScoreRows.Propagation.Assembly.Moving
open Torus.ParityClover
variable {N : Shape} {α : ℝ}
variable {F G : Frame r X z}

open Torus.ParityClover.Flow
variable {H U V W Z : ℝ}

def Frame.pullTangent (e : F = G) (A : G.Tangent) : F.Tangent := e.symm ▸ A

theorem Frame.pull_data (e : F = G) {J : Laws F.grid} {K : Laws G.grid}
    (q : HEq J K) (A : G.Tangent)
    (d : ReentryData K.a G.state.φ G.state.ψ A H U V W Z) :
    ReentryData J.a F.state.φ F.state.ψ (Frame.pullTangent e A) H U V W Z := by
  subst G
  cases eq_of_heq q
  exact d

lemma probe_const (f : ℝ → ℂ) (a : ℂ) :
    Probe.second (fun x => f x - a) = Probe.second f := by
  funext x
  rw [Probe.second,Probe.second]
  ring

theorem substitute_data {D : Field N → ℂ} {A : Fields N}
    {f f' : Fin 2 → Field N → ℂ} {g g' : Field N → ℂ} {a : ℂ}
    (d : ReentryData D f g A H U V W Z)
    (m : ∀ i, f i =ᶠ[𝓝 1] f' i) (b : g =ᶠ[𝓝 1] fun Y => g' Y - a) :
    ReentryData D f' g' A H U V W Z := by
  obtain ⟨live,phase,marks,pair⟩ := d
  have h := identity_limit (Clover.path_tangent A)
  refine ⟨live,phase,fun i => (marks i).congr' ?_,pair.congr' ?_⟩
  · have t := (probe_germ ((m i).comp_tendsto h)).filter_mono (nhdsGT_le_nhdsNE 0)
    exact t.mono fun x hx => congrArg Complex.im hx
  have z := (probe_germ (b.comp_tendsto h)).filter_mono (nhdsGT_le_nhdsNE 0)
  simp only [Function.comp_def,probe_const] at z
  exact z

namespace Linked
variable (t : Linked r X ρ initial h) (i j : Fin (h.n+1)) (n : i.val+1 = j.val)

theorem join (n : i.val+1 = j.val) : (t.edge i).last = (t.edge j).first :=
  (t.after i).trans ((congrArg t.frame n).trans (t.before j).symm)

def reentry (n : i.val+1 = j.val) (q : t.Readings) (Y : t.High j) : (t.edge i).last.Tangent :=
  Frame.pullTangent (t.join i j n) ((t.edge j).high (t.pairCores q j) Y)

theorem previous (q : t.Readings) (Y : t.High j) (equiv : (t.priorBond j).exactOn) :
    let u := t.signed q j
    let v := t.edge i
    ReentryData (v.w.J.out v.w.U.cut v.w.hs).a v.e.φ v.e.ψ
      (t.reentry i j n q Y) (u.H Y) (u.XY Y) (u.HX Y) (u.HY Y) (u.HXY Y) :=
  Frame.pull_data (t.join i j n) (J:=((t.edge i).w.J.out (t.edge i).w.U.cut (t.edge i).w.hs))
    (K:=(t.edge j).w.J) (Sigma.mk.inj (t.successive i j n)).2 _ (t.read_input q j Y equiv)

#print axioms Frame.pull_data
#print axioms substitute_data
#print axioms previous
end Linked
end Carry
end YMCS.Marked.XJ.Match.Compatible
end
