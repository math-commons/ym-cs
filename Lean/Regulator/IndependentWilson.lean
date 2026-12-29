import WilsonRooted

open Matrix Filter Finset
open scoped Topology ComplexConjugate Matrix.Norms.L2Operator Classical
namespace YMCS.Torus.WilsonFree
noncomputable section
variable {N : Shape}

open YMCS.Ward.Path YMCS.RootCount YMCS.AbsoluteSeries YMCS.KernelRows
open YMCS.SpectralRows YMCS.SpatialCost Real
open YMCS.RowSubstitution YMCS.Evaluation YMCS.AbsoluteComposition
open YMCS.MeanSeries
variable {J : Type} {r ρ : ℝ}
variable {K : ℝ} {p : J → Point N 1} {hr : 0 ≤ r}

abbrev PairLabel (N : Shape) := Bool × (Site N × Axis) × Axis
abbrev Family (N : Shape) := A (PairLabel N →₀ ℕ)

def pointAt : PairLabel N → Point N 1 := fun i => locate i.2.1.1

def raw (N : Shape) (b : Bool) : Input N (PairLabel N) :=
  fun e i => letter (b,e,i) 1

theorem raw_fits (N : Shape) (b : Bool) (hr : 0 ≤ r) : Fits pointAt hr (raw N b) 1 := by
  intro e i
  rw [raw,letter,atomCost]
  simp [w,Finsupp.support_single,pointAt]

def Cube (t : Vacuum.Space N) := ∀ e i, |t e i| ≤ 1

lemma cube_zero (N : Shape) : Cube (0 : Vacuum.Space N) := by
  intro e i
  simp

def sample {t s : Vacuum.Space N} (ht : Cube t) (hs : Cube s) : Value (PairLabel N →₀ ℕ) :=
  unitPoint (fun i => if i.1 then s i.2.1 i.2.2 else t i.2.1 i.2.2) (by
    intro i
    split
    · exact hs _ _
    · exact ht _ _)

lemma sample_real {t s : Vacuum.Space N} (ht : Cube t) (hs : Cube s) :
    RealPoint (sample ht hs) := unit_real _ _

lemma sample_reads {t s : Vacuum.Space N} (ht : Cube t) (hs : Cube s) :
    Reads (raw N false) (sample ht hs) t ∧ Reads (raw N true) (sample ht hs) s := by
  refine ⟨⟨ht,?_⟩,⟨hs,?_⟩⟩ <;> intro e i <;> simp [sample,raw,letter_eval]

lemma sample_diag {t : Vacuum.Space N} (ht : Cube t) (k : ℤ)
    {V : Coeff N (PairLabel N)} (b : Base pointAt r K ρ (raw N false) V) (x : Site N) :
    evaluate (sample ht ht) (localLog k ρ (raw N false) V (raw N true) x) = 0 := by
  obtain ⟨h,l⟩ := sample_reads ht ht
  have a : chart ρ t = rotate 1 (chart ρ t) := by ext; simp [rotate]
  have e := site_invariant b b b.fits (raw_fits _ _ _) (sample_real ht ht) (sample_real ht ht)
    h h h l 1 a a k x
  rw [e,log_same,map_zero]

structure RootLaw (N : Shape) (k : ℤ) (r K ρ : ℝ) (F : Site N → Family N) : Prop where
  disk : Disk r K ρ
  cost : ∀ x, SpatialCost.cost (w pointAt disk.data.pos.le {locate x}) (F x) ≤
    (k.natAbs:ℝ) * 8 * size r K ρ
  nz : ∀ t : Vacuum.Space N, Cube t → determinant k (chart ρ t) ≠ 0
  value : ∀ {t s : Vacuum.Space N} (ht : Cube t) (hs : Cube s),
    Complex.exp (∑ x, evaluate (sample ht hs) (F x)) =
      determinant k (chart ρ s) / determinant k (chart ρ t)
  diagonal : ∀ {t : Vacuum.Space N} (ht : Cube t) x, evaluate (sample ht ht) (F x) = 0
  invariant : ∀ {t s t' s' : Vacuum.Space N} (ht : Cube t) (hs : Cube s)
    (ht' : Cube t') (hs' : Cube s') (g : Frames N),
    chart ρ t' = rotate g (chart ρ t) → chart ρ s' = rotate g (chart ρ s) →
    ∀ x, evaluate (sample ht' hs') (F x) = evaluate (sample ht hs) (F x)

theorem rooted (d : Disk r K ρ) (N : Shape) (k : ℤ) :
    ∃ F, RootLaw N k r K ρ F := by
  obtain ⟨V,b⟩ := base_exists d (raw_fits N false _)
  have f := raw_fits N true d.data.pos.le
  refine ⟨localLog k ρ _ V (raw N true),d,site_cost b f k,?_,?_,?_,?_⟩
  · exact fun _ ht => denominator b (sample_reads ht ht).1 k
  · exact fun ht hs => exp_ratio b f (sample_real ht hs)
      (sample_reads ht hs).1 (sample_reads ht hs).2 k
  · exact fun ht => sample_diag ht k b
  · intro t s t' s' ht hs ht' hs' g a c
    exact site_invariant b b f f (sample_real ht hs) (sample_real ht' hs')
      (sample_reads ht hs).1 (sample_reads ht hs).2 (sample_reads ht' hs').1
      (sample_reads ht' hs').2 g a c k

theorem uniform_rooted : ∃ r K δ, 0 < δ ∧ ∀ ρ, 0 ≤ ρ → ρ ≤ δ →
    ∀ (N : Shape) (k : ℤ), ∃ F, RootLaw N k r K ρ F := by
  obtain ⟨r,K,d⟩ := uniform_propagator
  obtain ⟨δ,h,t⟩ := disk_size d
  exact ⟨r,K,δ,h,fun ρ a b => rooted (t ρ a b)⟩


end
end YMCS.Torus.WilsonFree
