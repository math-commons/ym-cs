import WSignedThermal
/-! Every refining sequence admits a common sharp and fixed-momentum dynamical extraction. -/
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

abbrev Lengths (l : ℕ+) (h : ℕ+) (α : ℝ) := probeLengths l h.val (fun _ => 10*α)
abbrev aligned (l : ℕ+) (k : ℕ) (h : ℕ+) (α z : ℝ) :=
  Profile.curve (Mesh l h) (ScaleAt l h z) k
    (fun i => boxSquare (Mesh l h i) (side l h.val (10*α) i))

def Witness (l : ℕ+) (k : ℕ) (h : ℕ+) (θ α z : ℝ) (φ : ℕ → ℕ) :=
  ∃ (G : ℝ → ℝ) (R : Responses) (m : Index) (s : ℝ),
    Profile.Represents (span (Mesh l h) ∘ φ) (aligned l k h α z ∘ φ) atTop G ∧
    Interior θ G ∧ Dynamic G ∧
    TorusLimit (Mesh l h ∘ φ) (ScaleAt l h z ∘ φ) k (Lengths l h α ∘ φ) θ R ∧
    Odd (m 0) ∧ s ∈ Set.Ioo (0:ℝ) (1/2) ∧
    (curve R 0 m (1/2)).re < (curve R 0 m s).re ∧ G (1/2) < G s

theorem Regime.extract (r : Regime l k h t θ α z)
    (side₀ : 10*α ∈ Set.Ioc (0:ℝ) t) {φ : ℕ → ℕ} (i : StrictMono φ) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ Witness l k h θ α z (φ ∘ ψ) := by
  have d : Aperture (Mesh l h ∘ φ) (ScaleAt l h z ∘ φ) k (Lengths l h α ∘ φ) θ :=
    fun _ => (r.1.fixed side₀).pull i.tendsto_atTop
  obtain ⟨ψ,R,W,g,a,b⟩ := joint_choice d
  obtain ⟨δ,η,S,d₀,d₁,e,_,find⟩ := r.detected
  obtain ⟨m,_,o,_,_,s,hs,j⟩ := find (φ ∘ ψ) (fun _ => 10*α) 0 R (i.comp g) rfl a
  have y : 0 < s := (sq_pos_of_pos d₀).trans_le hs.1
  have f : s < 1/2 := hs.2.trans_lt d₁
  have z₀ : s ∈ Set.Ioo (0:ℝ) 1 := ⟨y,by linarith only [f]⟩
  have m₀ := e.trans_le j
  have l₀ := sharp_gain a b z₀ m₀
  have u := sharp_rep a b 0
  have v := (a.tests 0).interior u
  exact ⟨ψ,g,sharp W 0,R,m,s,u,v,dynamical v z₀ l₀,a,o,⟨y,f⟩,sub_pos.mp m₀,l₀⟩

#print axioms Regime.extract

end YMCS.Torus.WilsonLoop.Profile.Quadrature.Reconstruction.Momentum
