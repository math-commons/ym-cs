import WSignedJoint
/-! One common list of physical momenta and one energy interval work for all joint continuum limits. -/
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

namespace IntegerLevel
open YMCS.Torus.WilsonLoop.Marked.Ball.Slot.Signal (paired mean_invariant rebased_kernel)
variable {β : ℝ} {a b : ℕ} {j : ℤ}

open SpectralOrder BandSignal
variable {M : ℕ → Shape} {b₀ : ℕ → ℝ} {L : ℕ → ℕ → ℕ} {R : Responses}
    {W : ℕ → ℕ → ℝ → ℂ} {p : ℕ} {m : Index} {c γ r w ε : ℝ}

def Spectrum (l : ℕ+) (j : ℤ) (h : ℕ+) (θ α z : ℝ) :=
  ∃ (c γ r w ε : ℝ) (S : Finset Index), 0 < c ∧ c < 1/2 ∧ 0 < γ ∧
    0 < r ∧ r < w ∧ 0 < ε ∧ (∀ m ∈ S, Odd (m 0)) ∧
    ∀ s : ℕ → ℝ, ∀ p : ℕ, s p = 10*α → ∀ φ : ℕ → ℕ, StrictMono φ →
      ∀ R W C, Joint l j h θ z s φ R W C →
        ∃ m ∈ S, MeasuredPair (Mesh l h ∘ φ) (ScaleAt l h z ∘ φ) j
          (side l h.val (10*α) ∘ φ) (sharp W p)
          (fun t => (curve R p (signed j m) t).re) m c γ r w ε

lemma unsigned (j : ℤ) (m : Index) : signed j (signed j m) = m := by
  unfold signed
  split <;> simp

theorem spectrum_of_tail (u : StableTail l j.natAbs h θ α z) : Spectrum l j h θ α z := by
  obtain ⟨c,γ,r,w,ε,S,c₀,c₁,g,x,y,e,o,_,v⟩ := u
  refine ⟨c,γ,r,w,ε,S.image (signed j),c₀,c₁,g,x,y,e,?_,?_⟩
  · intro m d
    obtain ⟨n,b,rfl⟩ := mem_image.mp d
    exact signed_odd j (o n b)
  intro s p a φ i R W C J
  obtain ⟨⟨m,b,d⟩,z₀⟩ := v φ s p R i a J.tests
  refine ⟨signed j m,mem_image_of_mem _ b,?_⟩
  rw [unsigned,← a]
  exact measured J.tests J.origin J.space c₀ c₁ g (z₀ m b d)

#print axioms spectrum_of_tail

end IntegerLevel
end YMCS.Torus.WilsonLoop.Profile.Quadrature.Reconstruction.Momentum
