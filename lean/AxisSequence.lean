import RotatedSequence
import AxisFrames

/-! # A fixed coordinate window for the actual phase-normalized sequence -/
namespace KT3.SerreRestriction
open CategoryTheory Filter Topology TopologicalSpace Bundle
open ANNS.ChapterII ANNS.ChapterII.Ringed
open ANNS.ChapterIII.ComplexGeometry HolBundle
open ANNS.ScalarExteriorProduct Step2Flat
open ANNS.ManifoldExteriorDerivative
open StructureDual CanonicalDual IdealSequence SerreTube KahlerOne
open scoped Topology Classical ContDiff Manifold
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 8000
set_option maxHeartbeats 3400000
set_option synthInstance.maxHeartbeats 220000

variable {X Y : TopCat.{0}}
    [CompactSpace X] [T2Space X] [CompactSpace Y] [ConnectedSpace Y]
    {AX : Atlas X} {A : Atlas Y} {q : ℕ}
    {bx : AX.Pure (q+1+1)} {by' : A.Pure (q+1)}
    {i : A.object ⟶ AX.object} (hi : ClosedEmbedding.Presentation i)
    (gx : Fundamental.Metric bx)
open ANNS.NormalTube ANNS.ChapterIII.ComplexTangent
set_option synthInstance.maxSize 65536

open ANNS LaurentFamily

open ANNS.BoxFormStokes


open KT3.Normal MovingChart


open ANNS.ChapterIII ANNS.ChapterIII.UedaEstimate ANNS.ChapterIII.UedaEstimate.Cech
open ANNS.ChapterII.OrderedCech ANNS.ChapterIII.FiberExpansion
open NormalCover
open Leading Laurent Set
open ANNS.ManifoldSimplexCurrents
attribute [local instance] testGroup testComplex testReal testFiber tangentFinite
variable [SecondCountableTopology X] [T2Space Y]
    {J Q : Type} {O : J → Opens Y} {F : LaurentFamily A O Q}
    (s : ∀ n, F.Example n) (b : J → ℕ → ℂ) (hb : ∀ j, LocalRate s j (b j))
    (m : ℕ) (gy : Fundamental.Metric by') (v : Space gy) (w : HolOne bx)
    (a : PoleForm hi bx by')

namespace StepTwo

variable [MeasurableSpace Y] [BorelSpace Y]
    {hi gx gy} {C : NormalCover hi gx by'} (P : Panels C gy)
    {t : ℝ} (ht : 0 < t) (hr : t < P.radius)
    {V : Submodule ℂ (Space gy)} {η : ℕ → Space gy} (L : OrthogonalLimit V η)
    (lift : V →ₗ[ℂ] HolOne bx) (k : ℕ)


variable {s b k} {T : ∀ n, Turns s (n+k)} (Z : Alignment s b k T)

/-- The base phases are shared by the entire sequence, independently of the radius. -/
structure AxisSequence where
  S : Set ℕ
  large : S ∈ (atTop : Filter ℕ)
  data : ∀ n ∈ S, AxisAtlas hi gx s b (L.φ n + k) gy (L.b (L.φ n))
    (lift (L.parameter n)) (P.innerTube ht hr).Ω (T (L.φ n)) (Z.phase (L.φ n))

variable {P ht hr L lift Z}

namespace AxisSequence
variable (D : AxisSequence P ht hr L lift Z)

def atlas : AtlasSequence s b P ht hr L lift k where
  S := D.S
  large := D.large
  data n h := (D.data n h).pointed (fun j => Z.c j (L.φ n)) (Z.formula (L.φ n))

/-- We use a common chart on a tail, but allow arbitrary renumbering of
the covering patches, and arbitrary variation of the frame potentials. -/
def stable (j : chartIndex bx) (R : ResidueStalks.Patch i bx by')
    (W : AdaptedLaurent F (H (q+1+1))) : Prop :=
  ∀ᶠ n in atTop, ∃ hn : n ∈ D.S, ∃ r : (D.data n hn).I,
    let l := (D.data n hn).patch r
    l.j = j ∧ l.R = R ∧ l.D = W

variable (hx : gx.Kahler) (f : ℕ → PoleForm hi bx by')
    (hb : ∀ j, LocalRate s j (b j))
    (hc : ∀ᶠ n in atTop, ClosedAt hx f lift L n)

abbrev seq (D : AxisSequence P ht hr L lift Z)
    (hc : ∀ᶠ n in atTop, ClosedAt hx f lift L n) :=
  D.atlas.realize hx f hb hc

abbrev alpha (hi : ClosedEmbedding.Presentation i) (gx : Fundamental.Metric bx)
    (L : OrthogonalLimit V η) (j : chartIndex bx) (n : ℕ) :=
  letI := bx.charted
  coordinate (PoleChart.chosen bx j) (Projected.connection hi gx gy (L.b (L.φ n)))

abbrev beta (lift : V →ₗ[ℂ] HolOne bx) (L : OrthogonalLimit V η)
    (j : chartIndex bx) (n : ℕ) :=
  letI := bx.charted; -(coordinate (PoleChart.chosen bx j) (mixed bx (lift (L.parameter n))))

def axis (i : A.object ⟶ AX.object) (j : chartIndex bx) (W : AdaptedLaurent F (H (q+1+1))) :=
  PoleChart.chosen bx j (i.val.base W.origin)

def reads (j : chartIndex bx) (R : ResidueStalks.Patch i bx by')
    (W : AdaptedLaurent F (H (q+1+1))) (n : ℕ) (e : H (q+1+1) → ℂ) : Prop :=
  letI := bx.charted
  letI := bx.real ∞
  let c := PoleChart.chosen bx j
  let S := D.seq hx f hb hc
  let B := P.innerTube ht hr
  ∃ (M : TubeFrame W.U (alpha hi gx L j n) (beta lift L j n))
    (N : W.Numerator (beta lift L j n) (2*(q+1))),
    let Q := W.patch s b hb (L.φ n+k) M N
    N.N = PoleChart.numerator hi R j (f n) ∧ M.ε = e ∧
    e (axis i j W) = (Z.phase (L.φ n)).u W.k W.origin ∧
    (∀ z ∈ W.V, c.symm z ∈ B.D.boundary →
      Q.A z = coordinate c (scalarForm (centers bx) (S.primitive n).val) z) ∧
    (∀ z ∈ W.U, c.symm z ∈ B.Ω →
      Q.B z = coordinate c (scalarForm (centers bx) (S.B n).val) z)

theorem read_stable {j : chartIndex bx} {R : ResidueStalks.Patch i bx by'}
    {W : AdaptedLaurent F (H (q+1+1))} (h : D.stable j R W) :
    ∃ e : ℕ → H (q+1+1) → ℂ, ∀ᶠ n in atTop, D.reads hx f hb hc j R W n (e n) := by
  let := bx.charted
  let := bx.real ∞
  have ha : ∀ᶠ n in atTop, ∃ e, D.reads hx f hb hc j R W n e := by
    filter_upwards [h,hc] with n hn hcl
    obtain ⟨hs,r,hj,hr',hw⟩ := hn
    subst j R W
    let l := (D.data n hs).patch r
    let N := localNumerator (f n) hx lift (L.parameter n) l hcl
    let S := D.seq hx f hb hc
    have hs' : n ∈ S.S := ⟨hs,hcl⟩
    have he := S.formulas hs'
    refine ⟨l.frame.ε,l.frame,N,rfl,rfl,(D.data n hs).origin r,?_,?_⟩
    · intro z hz hy
      exact (he.2.1 (ULift.up r) z hz hy).eq_of_nhds.symm
    · intro z hz hy
      exact (he.2.2 (ULift.up r) z hz hy).eq_of_nhds.symm
  choose! e he using fun n => show (∃ e, D.reads hx f hb hc j R W n e) →
    ∃ e, D.reads hx f hb hc j R W n e from id
  exact ⟨e,ha.mono he⟩

end AxisSequence
end StepTwo
end
end KT3.SerreRestriction
#print axioms KT3.SerreRestriction.StepTwo.AxisSequence.atlas
#print axioms KT3.SerreRestriction.StepTwo.AxisSequence.read_stable
