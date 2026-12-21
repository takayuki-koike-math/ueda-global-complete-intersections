import AxisWindowLimit
import AxisUniform
import CompactStokes

/-! # Uniform convergence of the actual forms in the two domains -/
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
set_option maxHeartbeats 950000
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

variable {P ht hr L lift Z}

namespace AxisSequence
variable (D : AxisSequence P ht hr L lift Z)

open ANNS.ManifoldFormMaps


variable (hx : gx.Kahler) (f : ℕ → PoleForm hi bx by')
    (hb : ∀ j, LocalRate s j (b j))
    (hc : ∀ᶠ n in atTop, ClosedAt hx f lift L n)
    (hl : ∀ j x, x ∈ O j → Tendsto (fun n => (T n).log j x) atTop (𝓝 0))

namespace Window
variable {D} {x : X} (B : D.Window x)

def Numerators (a : PoleForm hi bx by') :=
  TendstoUniformlyOn (fun n => PoleChart.numerator hi B.R B.j (f n))
    (PoleChart.numerator hi B.R B.j a) atTop B.K

theorem _root_.KT3.OrthogonalLimit.shift {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {V : Submodule ℂ H} {η : ℕ → H} (M : OrthogonalLimit V η) (k : ℕ) :
    Tendsto (fun n => M.φ n + k) atTop atTop :=
  (show StrictMono (fun n => M.φ n + k) from
    fun _ _ h => Nat.add_lt_add_right (M.strict h) _).tendsto_atTop

include hl in
theorem frames (e : ℕ → H (q+1+1) → ℂ)
    (he : ∀ᶠ n in atTop, D.reads hx f hb hc B.j B.R B.W n (e n)) :
    TendstoUniformlyOn (fun n z => b B.W.k (L.φ n+k) * e n z) (fun _ => 1) atTop B.larger := by
  let := bx.charted
  apply axis_uniform hi gx gy lift L B.j _ e B.W.ho
    (fun _ hz => (B.geometry.1 hz).1) B.bounded B.withinChart B.convex B.center
    (fun n => (hb B.W.k).1 _)
  · refine ((Z.limit T (hl B.W.k B.W.origin B.W.mem)).comp L.strict.tendsto_atTop).congr' ?_
    filter_upwards [he] with n hn
    obtain ⟨M,N,_,_,h0,_⟩ := hn
    rw [h0]
    rfl
  · filter_upwards [he] with n hn
    obtain ⟨M,N,_,eq,_⟩ := hn
    exact ⟨M,fun z _ => congrFun eq z⟩


include hl in
theorem boundary_limit (a : PoleForm hi bx by') (hN : B.Numerators f a) :
    letI := bx.charted
    letI := bx.real ∞
    let c := PoleChart.chosen bx B.j
    let S := D.seq hx f hb hc
    TendstoUniformlyOn (fun n => coordinate c (scalarForm (centers bx) (S.primitive n).val))
      (coordinate c (scalarForm (centers bx) (PoleChart.extension hi gx a ht).val)) atTop
      B.boundary := by
  let := bx.charted
  let := bx.real ∞
  intro c S
  obtain ⟨e,he⟩ := D.read_stable hx f hb hc B.fixed
  have hp := B.frames hx f hb hc hl e he
  have hsub : B.boundary ⊆ B.K := inter_subset_left
  unfold Numerators at hN
  have ht' := B.W.A_eventually (α := alpha hi gx L B.j) (β := beta lift L B.j)
    (a := fun n => coordinate c (scalarForm (centers bx) (S.primitive n).val))
    s b hb (L.shift k) (B.part_compact (P.innerTube ht hr).D.boundary_closed) B.outside B.shared
    (hN.mono hsub) (hp.mono (hsub.trans B.incl))
    (by
      filter_upwards [he] with n hn
      obtain ⟨M,N,hN',he',_,hA,_⟩ := hn
      exact ⟨M,N,fun z _ => congrFun hN' z,fun z _ => congrFun he' z,
        fun z hz => hA z (B.outside hz) hz.2⟩)
  intro u hu
  filter_upwards [ht' u hu] with n hn z hz
  rw [B.extension a hz]
  exact hn z hz

theorem bulk_limit (a : PoleForm hi bx by') (hN : B.Numerators f a) :
    letI := bx.charted
    letI := bx.real ∞
    let c := PoleChart.chosen bx B.j
    let S := D.seq hx f hb hc
    TendstoUniformlyOn (fun n => coordinate c (scalarForm (centers bx) (S.B n).val))
      (fun _ => 0) atTop B.interiorSet := by
  let := bx.charted
  let := bx.real ∞
  intro c S
  obtain ⟨e,he⟩ := D.read_stable hx f hb hc B.fixed
  have hsub : B.interiorSet ⊆ B.K := inter_subset_left
  unfold Numerators at hN
  refine B.W.B_eventually (α := alpha hi gx L B.j) (β := beta lift L B.j)
    s b hb (L.shift k) (B.part_compact (P.innerTube ht hr).D.closed)
    (hsub.trans B.sub) B.shared (hN.mono hsub) B.active ?_ ?_
  · intro l hl'
    obtain ⟨Y,tY,cY,Q,hQ⟩ := B.discs l hl'
    exact ⟨Y,tY,cY,Q,fun y hy => hQ y (hsub hy)⟩
  · filter_upwards [he] with n hn
    obtain ⟨M,N,hN',_,_,_,hB⟩ := hn
    exact ⟨M,N,fun z _ => congrFun hN' z,fun z hz => hB z (B.sub hz.1) hz.2⟩

end Window

include hl in
theorem coefficients (a : PoleForm hi bx by')
    (h : ∀ x ∈ (P.innerTube ht hr).Ω, ∃ B : D.Window x, B.Numerators f a) :
    ((D.seq hx f hb hc).tube a).toRegularized.toChart.toFixed.Coefficients := by
  let := bx.charted
  let := bx.real ∞
  constructor
  · intro x h'
    obtain ⟨B,hN⟩ := h x ((P.innerTube ht hr).D.boundary_subset h')
    exact ⟨B.j,B.source,B.K,B.nhds,B.boundary_limit hx f hb hc hl a hN⟩
  · intro x h'
    obtain ⟨B,hN⟩ := h x h'
    refine ⟨B.j,B.source,B.K,B.nhds,?_⟩
    have hB := B.bulk_limit hx f hb hc a hN
    intro u hu
    filter_upwards [hB u hu] with n hn z hz
    exact hn z hz

end AxisSequence
end StepTwo
end
end KT3.SerreRestriction

#print axioms KT3.SerreRestriction.StepTwo.AxisSequence.Window.frames
#print axioms KT3.SerreRestriction.StepTwo.AxisSequence.Window.boundary_limit
#print axioms KT3.SerreRestriction.StepTwo.AxisSequence.Window.bulk_limit
#print axioms KT3.SerreRestriction.StepTwo.AxisSequence.coefficients
