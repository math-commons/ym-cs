import CrossDiameter

/-!
# The outstanding lattice-unit test

The mixed sector vanishes unconditionally. For the other three labels
one scalar sum on each family of rectangles detects the vanishing of
all nonempty centered moments in lattice units.
-/

set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.XJ.Match.Cross.Gram.Board
open Torus Torus.Rigid Cyclic Stencil Replicas
open Shell Shell.LocalPhase Shell.Unpaired
open Torus.Bridge Torus.Vacuum
open Half Reversal Bridge.Plane LinkRP
open Refinement SiteRegularity CutSpectra
open Chart Ward Torus.Bridge.Strip
open YMCS.StripPrice YMCS.StripPrice.Cut

variable {α : Type} {H : Filter α} {w : α → Mesh 1} {L : Period}
variable {n m d : ℕ} {X : Samples n} {S : Finset (Fin n)}
variable {x : Marks w n} {ρ σ : ℝ} {k : ℤ} {j : Axis} {p : Label}

variable {v R : α → ℝ} {B : Label → Prop}

def latticeMass (k : ℤ) (o : Mesh 1) :=
  ∑ j : Axis, ‖centeredY k (fun _ => Cyclic.diag j) (pairAtPole o)‖

def VanishingMass (k : ℤ) (H : Filter α) (v : α → ℝ) :=
  ∀ {L : Period} (h : L ∈ sizes) {ρ : ℝ} (r : 0 < ρ)
    {w : α → Mesh 1}, AtSpacing v w → Tendsto w H (approach thermalNode L) →
    Tendsto (fun u => latticeMass k (auxiliary h r (w u))) H (𝓝 0)

def Collapse (k : ℤ) (H : Filter α) (v : α → ℝ) :=
  ∀ {n : ℕ} {X : Samples n}, 0 < n → X ∈ separated n → ∀ P : Fin n → Label,
    ∀ {w : α → Mesh 1} {x : Marks w n}, AtSpacing v w → x.Approaches H X →
      Tendsto (fun u => centeredY k P (x.obs u)) H (𝓝 0)

lemma centered_family (k : ℤ) (P : Fin n → Label) (x : Marks w n) (g : AtSpacing v w) :
    scaledWord k (fun u _ => ((v u^3:ℝ):ℂ)) P x = fun u => centeredY k P (x.obs u) := by
  funext u
  rw [← centered_cost]
  simp only [Complex.ofReal_pow,g u,scaledWord,factorAt]

lemma collapse_iff (k : ℤ) (H : Filter α) (v : α → ℝ) :
    Collapse k H v ↔ Invisible k H v (fun u => v u^3) (fun _ => True) := by
  constructor
  · intro a n X h P w x g t i _
    rw [centered_family k P x g]
    exact a (Fin.pos i) h P g t
  intro a n X b h P w x g t
  rw [← centered_family k P x g]
  exact a h P g t ⟨0,b⟩ trivial

lemma mixed_invisible (k : ℤ) (H : Filter α) (v : α → ℝ) :
    Invisible k H v (fun u => v u^3) ShearLabel := by
  intro n X h P w x g t i z
  rw [centered_family k P x g]
  exact mixed_decay k P i z h t

lemma centered_diameter (k : ℤ) (p : Label) (h : L ∈ sizes) (r : 0 < ρ)
    (g : AtSpacing v w) (u : α) :
    centeredY k (fun _ => p) (pairAtPole (auxiliary h r (w u))) =
    ((v u^3:ℝ):ℂ)^2 * localRead k (fun _ => p) (pairAtPole (auxiliary h r (w u))) := by
  rw [centered_scale,← Complex.ofReal_pow,← pow_mul]
  change ((↑((w u).a ^ (3*2)):ℂ) * _) = _
  rw [g u]

lemma mass_of_collapse (a : Collapse k H v) : VanishingMass k H v := by
  intro L h ρ r w g t
  have m : PoleTest k H v (fun u => v u^3) (fun _ => True) :=
    (pole_iff_invisible (microscopic_budget k H v)
    (B:=fun _ => True) (fun _ _ => trivial)).mpr ((collapse_iff ..).mp a)
  have y (j : Axis) :
      Tendsto (fun u => ‖centeredY k (fun _ => Cyclic.diag j) (pairAtPole (auxiliary h r (w u)))‖)
        H (𝓝 0) := by
    have q := (m (p:=Cyclic.diag j) trivial h r g t).norm
    rw [norm_zero] at q
    exact q.congr fun u => congrArg norm (centered_diameter k _ h r g u).symm
  simpa only [sum_const_zero,latticeMass] using tendsto_finsetSum univ (fun j _ => y j)

theorem collapse_of_mass (a : VanishingMass k H v) : Collapse k H v := by
  rw [collapse_iff,← pole_iff_invisible (B:=fun _ => True) (microscopic_budget k H v) (fun _ _ => trivial)]
  intro p _ L h ρ r w g t
  by_cases z : ShearLabel p
  · have m : PoleTest k H v (fun u => v u^3) ShearLabel :=
      (pole_iff_invisible (microscopic_budget k H v) (B:=ShearLabel)
      (fun _ d => d.turn)).mpr (mixed_invisible k H v)
    exact m z h r g t
  obtain ⟨j,rfl⟩ : ∃ j, p = Cyclic.diag j := by
    refine ⟨p.val.1,Subtype.ext (Prod.ext rfl ?_)⟩
    exact (not_ne_iff.mp z).symm
  refine squeeze_zero_norm' (Eventually.of_forall fun u => ?_) (a h r g t)
  rw [← centered_diameter k _ h r g u]
  exact single_le_sum (f:=fun j => ‖centeredY k (fun _ => Cyclic.diag j)
    (pairAtPole (auxiliary h r (w u)))‖) (fun _ _ => norm_nonneg _) (mem_univ j)

theorem lattice_criterion (k : ℤ) (H : Filter α) (v : α → ℝ) :
    Collapse k H v ↔ VanishingMass k H v :=
  ⟨mass_of_collapse,collapse_of_mass⟩

end YMCS.Marked.XJ.Match.Cross.Gram.Board
