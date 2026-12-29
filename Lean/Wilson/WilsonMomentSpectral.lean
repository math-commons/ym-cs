import WilsonMomentPresent
/-!
# A finite positive thermal measure for the connected profile
-/
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Filter Finset
open scoped Classical Topology ComplexConjugate ComplexOrder MatrixOrder Matrix.Norms.L2Operator
namespace YMCS.Torus.WilsonLoop.Profile.Quadrature
variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]

variable {n : ℕ} {F : ℕ → ℝ}
open Time.Beam
open scoped ENNReal NNReal
variable {G : ℝ → ℝ} {θ s t δ x : ℝ} {m : ℕ}

variable {D : ∀ n, Atoms n} {μ ν : FiniteMeasure Band} {f : Filter ℕ}

structure Spectral (G : ℝ → ℝ) (μ : FiniteMeasure Band) : Prop where
  middle : heat μ 0 = G (1/2)-1
  positive : ∀ᵐ x ∂(μ:Measure Band), 0 < x.val
  moments (t : ℝ) : -(1/2) < t →
    Integrable (fun x : Band => x.val ^ t) (μ:Measure Band)
  read (q : ℝ) : q ∈ Set.Ioo (0:ℝ) 1 →
    heat μ (q-1/2) + heat μ (1/2-q) = 2*(G q-1)

theorem spectral (g : Interior θ G) : ∃ μ, Spectral G μ := by
  obtain ⟨D,d⟩ := grids g
  obtain ⟨μ,f,u,a,m,c⟩ := obtain_mid d
  have r := fun δ p q => realize g d a m (δ:=δ) p q
  have h (t : ℝ) (v : 0 ≤ t) (b : t < 1/2) :
      heat μ t + heat μ (-t) = 2*(G (1/2-t)-1) := by
    obtain ⟨δ,y,z⟩ := exists_between b
    have p := v.trans_lt y
    obtain ⟨ν,e,j⟩ := r δ p z
    rw [e,undo_heat ν p (t:=t) (by linarith),undo_heat ν p (t:=-t) (by linarith)]
    exact j t v y
  refine ⟨μ,c,?_,?_,?_⟩
  · obtain ⟨ν,e,_⟩ := r (1/4) (by norm_num) (by norm_num)
    rw [e]
    exact clear _ _
  · intro t b
    obtain ⟨δ,y,z⟩ := exists_between (show max 0 (-t) < 1/2 from
      max_lt (by norm_num) (by linarith))
    obtain ⟨p,d'⟩ := max_lt_iff.mp y
    obtain ⟨ν,e,_⟩ := r δ p z
    rw [e]
    exact integrable_untilt ν p (by linarith)
  intro q hq
  rcases le_total q (1/2) with b|b
  · have j := h (1/2-q) (sub_nonneg.mpr b) (sub_lt_self _ hq.1)
    rw [neg_sub,sub_sub_cancel,add_comm] at j
    exact j
  have j := h (q-1/2) (sub_nonneg.mpr b) (by linarith [hq.2])
  rw [neg_sub,show (1:ℝ)/2-(q-1/2) = 1-q by ring,g.turn _ hq] at j
  exact j

#print axioms Spectral
#print axioms spectral
end YMCS.Torus.WilsonLoop.Profile.Quadrature
