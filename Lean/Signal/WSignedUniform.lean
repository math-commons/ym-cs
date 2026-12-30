import WSignedExtract
/-! Uniform nonvanishing and strict comparisons at fixed pairs of physical times, prior to extraction. -/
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

lemma uniform_lower (f : ℕ → ℝ)
    (good : ∀ φ : ℕ → ℕ, StrictMono φ → ∃ (ψ : ℕ → ℕ) (a : ℝ),
      StrictMono ψ ∧ 0 < a ∧ Tendsto (f ∘ (φ ∘ ψ)) atTop (𝓝 a)) :
    ∃ η : ℝ, 0 < η ∧ ∀ᶠ n in atTop, η ≤ f n := by
  by_contra bad
  have v (n : ℕ) : ∃ i : ℕ, n ≤ i ∧ f i < 1/((n:ℝ)+1) := by
    by_contra! h
    exact bad ⟨1/((n:ℝ)+1),by positivity,(eventually_ge_atTop n).mono h⟩
  choose r a b using v
  obtain ⟨φ,x,y⟩ := strictMono_subseq_of_id_le a
  obtain ⟨ψ,c,i,p,g⟩ := good _ y
  have t := (show Tendsto (fun n : ℕ => 1/((n:ℝ)+1)) atTop (𝓝 0) from
    tendsto_one_div_add_atTop_nhds_zero_nat).comp (x.comp i).tendsto_atTop
  exact p.not_ge (le_of_tendsto_of_tendsto g t
    (Eventually.of_forall fun n => (b (φ (ψ n))).le))

variable {s : ℝ} {x y : ℕ → ℤ}

def UniformSignal (l : ℕ+) (k : ℕ) (h : ℕ+) (α z : ℝ) :=
  (∀ t ∈ Set.Ioo (0:ℝ) 1, ∀ x : ℕ → ℤ, Near (span (Mesh l h)) atTop x t →
    ∃ η : ℝ, 0 < η ∧ ∀ᶠ n in atTop, η ≤ aligned l k h α z n (x n) - 1) ∧
  (∀ s ∈ Set.Ioo (0:ℝ) 1, ∀ t ∈ Set.Ioo (0:ℝ) 1, |s-1/2| < |t-1/2| →
    ∀ x y : ℕ → ℤ, Near (span (Mesh l h)) atTop x s → Near (span (Mesh l h)) atTop y t →
      ∃ η : ℝ, 0 < η ∧ ∀ᶠ n in atTop,
        η ≤ aligned l k h α z n (y n)-aligned l k h α z n (x n))

theorem Regime.uniform (r : Regime l k h t θ α z)
    (side₀ : 10*α ∈ Set.Ioc (0:ℝ) t) : UniformSignal l k h α z := by
  constructor
  · intro t₁ a x j
    refine uniform_lower _ ?_
    intro φ m
    obtain ⟨ψ,i,G,_,_,_,u,_,d,_⟩ := r.extract side₀ m
    have q := (m.comp i).tendsto_atTop
    exact ⟨ψ,G t₁-1,i,sub_pos.mpr (d.2.2.1 _ a),
      (u _ a (x ∘ (φ ∘ ψ)) (Tendsto.comp j q)).sub_const 1⟩
  intro s a t₁ b c x y g j
  refine uniform_lower _ ?_
  intro φ m
  obtain ⟨ψ,i,G,_,_,_,u,_,d,_⟩ := r.extract side₀ m
  have q := (m.comp i).tendsto_atTop
  exact ⟨ψ,G t₁-G s,i,sub_pos.mpr (d.2.2.2 _ a _ b c),
    (u _ b (y ∘ (φ ∘ ψ)) (Tendsto.comp j q)).sub
      (u _ a (x ∘ (φ ∘ ψ)) (Tendsto.comp g q))⟩

#print axioms Regime.uniform

end YMCS.Torus.WilsonLoop.Profile.Quadrature.Reconstruction.Momentum
