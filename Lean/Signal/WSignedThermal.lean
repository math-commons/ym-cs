import WSignedSharp
import WilsonSpacePacketActivity
/-! Nonzero positive-energy weight and strict time dependence of the actual sharp square. -/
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

variable {M : ℕ → Shape} {b : ℕ → ℝ} {L : ℕ → ℕ → ℕ} {R : Responses}
    {W : ℕ → ℕ → ℝ → ℂ} {p : ℕ} {m : Index} {x : ℕ → ℤ}
    (A : TorusLimit M b k L θ R)
    (w : Records M b k (sidesWithPoint L) (weightsWithPoint M) W)

open Time.Beam

lemma gain_strict {g a b : ℝ} (h : 0 < g) (j : 0 ≤ b) (e : g = a-b)
    {D : ℝ} (cost : ∀ r : ℝ, 2*r*g - r^2*a ≤ 2*D) : 0 < D := by
  have p : 0 < a := by linarith only [h,j,e]
  have w : 0 < 2*(g/a)*g-(g/a)^2*a := by
    rw [show 2*(g/a)*g-(g/a)^2*a = g^2/a by field_simp;ring]
    positivity
  linarith only [w,cost (g/a)]

include A w in
theorem sharp_gain (e : t ∈ Set.Ioo (0:ℝ) 1)
    (g : 0 < increase R p m t) :
    sharp W p (1/2) < sharp W p t := by
  have j := (Complex.nonneg_iff.mp (curve_pos A p m
    (show (1/2:ℝ) ∈ Set.Ioo (0:ℝ) 1 by constructor <;> norm_num))).1
  exact sub_pos.mp (gain_strict g j rfl (sharp_bound A w p m e))

def Dynamic (G : ℝ → ℝ) :=
  (∃ μ : FiniteMeasure Band, Spectral G μ ∧ Quadrature.Active μ) ∧
  (∀ μ : FiniteMeasure Band, Spectral G μ → Quadrature.Active μ) ∧
  (∀ t ∈ Set.Ioo (0:ℝ) 1, 1 < G t) ∧
    ∀ s ∈ Set.Ioo (0:ℝ) 1, ∀ t ∈ Set.Ioo (0:ℝ) 1,
      |s-1/2| < |t-1/2| → G s < G t

lemma dynamical {G : ℝ → ℝ} (u : Interior θ G) (e : t ∈ Set.Ioo (0:ℝ) 1)
    (i : G (1/2) < G t) : Dynamic G := by
  obtain ⟨μ,d⟩ := spectral u
  have active (ν : FiniteMeasure Band) (r : Spectral G ν) :=
    (midpoint_lower r e).2 i
  have p := active μ d
  refine ⟨⟨μ,d,p⟩,active,?_,?_⟩
  · exact fun _ h => Quadrature.Active.connected_all d p h
  · intro s a t b c
    have v := (strict_signal d (show s-1/2 ∈ interval by constructor <;> linarith [a.1,a.2])
      (show t-1/2 ∈ interval by constructor <;> linarith [b.1,b.2]) c).mpr p
    rwa [add_sub_cancel,add_sub_cancel] at v

#print axioms sharp_gain
#print axioms dynamical

end YMCS.Torus.WilsonLoop.Profile.Quadrature.Reconstruction.Momentum
