import TwoReadFit

/-!
# A single additional late reading on each base controls all time scales
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory Real
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.InfiniteBox.Cylinder
open Torus Torus.Rigid Torus.Bridge Cyclic
open Half Reversal Bridge.Plane LinkRP
open XJ XJ.Match XJ.Match.Cross.Gram.Board
open LengthChange (Port rect test count side mass square change)
open XJ.Match.Cross.Gram Shell.Unpaired
open Chart (dim)
open Padding
open BoxControl (full unit cut fine arm band length)
open Torus.ShortTrace Torus.ObservationGrid Five.Exterior
variable {N : Shape} {a b c d r s t l n m : ℕ} {H K : ℝ}
  {w : Mesh 1} {p : Fin m → Label} {x : Fin m → Site N}
  {P : Plan m} {D : Plan n} {L : Period} {G : Mesh 1 → Mesh 1}
  {X Y T U V μ C u v : ℝ} {A B : Beam} {Z₀ : Period → ℝ} {W : ℕ → ℝ} {f : ℝ → ℝ}
open Five.Exterior.LimitRank (Z)
variable {z : ℝ}

variable {ι : Type*} {J : Filter ι} {B₀ : ι → Base} {times : ι → ℝ} {N₀ : ι → ℕ}
open scoped InnerProductSpace ENNReal
open Stress (unitWeight heatMass unit_bounds heat_mass_sum)
variable {R Q : ℝ} {g : ℝ → ℂ}
open LimitRank (Fast pref Uniform)
variable {κ η δ ε γ M ρ σ τ : ℝ} {c₀ c₁ c₂ : ℂ} {sp : Spectrum (Stress.rect Z₀)}
variable {S : Base}

def AtProbe (f : ℝ → ℝ) (g : ℝ → ℂ) (U : ℝ) (c : ℂ) (δ : ℝ) :=
  ∃ V, Probe f U V ∧ dist (g V) c ≤ δ

def AtAll (J : Filter ι) (B : ι → Base) (N : ι → ℕ) (l : ℕ) (P : Plan m) :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ i in J, InsideRadius (B i) l P (anchorTime N i) ε

def Tests (J : Filter ι) (B : ι → Base) (N : ι → ℕ) (l : ℕ) (P : Plan m)
    (Z₀ : Period → ℝ) :=
  ∀ δ : ℝ, 0 < δ → ∀ᶠ i in J,
    AtProbe (baseTrace Z₀ (B i)) (torus l (B i).x (B i).y P) (anchorTime N i) (plane l P) δ

lemma AtAll.tests (w : AtAll J B₀ N₀ l P) (Z₀ : Period → ℝ) :
    Tests J B₀ N₀ l P Z₀ := by
  intro δ p
  filter_upwards [w δ p] with i a
  obtain ⟨V,j⟩ := exists_probe (baseTrace Z₀ (B₀ i)) (anchorTime N₀ i)
  exact ⟨V,j,a V j.1⟩

lemma cost_small (H : ℝ) (c : ℂ) (e : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧
      √(H*δ) + δ*‖c‖ + 9*(√(H*δ) + δ*‖c‖ + 3*δ) < ε := by
  have w : Tendsto (fun z : ℝ => z) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have b := (w.const_mul H).sqrt.add (w.mul_const ‖c‖)
  have h := b.add ((b.add (w.const_mul 3)).const_mul 9)
  simp only [mul_zero,zero_mul,zero_add,Real.sqrt_zero] at h
  exact ((eventually_mem_nhdsWithin (s:=Set.Ioi (0:ℝ)) (a:=0)).and
    (h.eventually (gt_mem_nhds e))).exists

lemma AtProbe.uniform {h : HeatList f W} {p : 0 < R}
    (u : AtProbe f g U c₀ δ) (a : Expansion h p g K) (j : R < U)
    (y : TwoWeights f W U δ) (k : |K| ≤ H) (q : dist (g U) c₀ ≤ δ)
    (v : √(H*δ) + δ*‖c₀‖ + 9*(√(H*δ) + δ*‖c₀‖ + 3*δ) < ε) :
    ∀ T, U ≤ T → dist (g T) c₀ ≤ ε := by
  obtain ⟨V,t,b⟩ := u
  intro T x
  exact ((a.affine j y.1 y.2.2.2 k c₀).bound h (p.trans j) y.2.2.1 y.2.1 t q b x).trans v.le

#print axioms AtAll.tests
#print axioms cost_small
#print axioms AtProbe.uniform

end YMCS.Marked.InfiniteBox.Cylinder
