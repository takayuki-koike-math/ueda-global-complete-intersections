import CLPTTransport
import CLPTSolvable
import CLPTMonoFrame
import CLPTSmall
import FlatCharacters

/-! # The transport test for the ideal line tensored by a small flat character -/
open CategoryTheory TopologicalSpace Filter
open scoped Topology Classical
open ANNS.ChapterII ANNS.ChapterII.Ringed
open ANNS.ChapterIII ANNS.ChapterIII.ComplexGeometry HolBundle
open ANNS.ChapterIII.UedaEstimate ANNS.ChapterIII.UedaEstimate.Cech
open OrderedCech OrderedCech.Comparison
attribute [local instance] OrderedCech.has_ext Cech.realModule
    AnalyticGeometry.Picard.Torus.complexOnO
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 8000
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 65536

namespace KT3.CI.CLPT
noncomputable section
open KahlerOne IdealSequence AnalyticGeometry

variable {X Y : TopCat.{0}} [T2Space X] [SecondCountableTopology X] [CompactSpace X]
    {A : Atlas Y} {AX : Atlas X} {i : A.object ⟶ AX.object}
    {q : ℕ} {bx : AX.Pure (q+1+1)}
    (hi : ClosedEmbedding.Presentation i) (by' : A.Pure (q+1))
    (gx : Fundamental.Metric bx) (hx : gx.Kahler)
    [MeasurableSpace X] [BorelSpace X]

/-- One may choose any presentation of the tensor product to make the two
squares commute.  The sheaf on the left is the actual kernel used in lifting. -/
def GaugeTransport (a : Space gx) : Prop :=
  ∃ E : HolBundle.Object AX 1,
    Nonempty (K (FlatPicard.realize AX (gauge gx hx a)).sheaf (IdealSequence.sheaf i) ≅ E.sheaf) ∧
    Transport E (parameter hi by' gx hx) q ⟨a,Submodule.mem_top⟩

theorem vanish_of_gauge (a : Space gx) (ht : GaugeTransport hi by' gx hx a)
    (hs : Solvable hi by' gx hx a) :
    Subsingleton (Serre.Group AX
      (K (FlatPicard.realize AX (gauge gx hx a)).sheaf (IdealSequence.sheaf i)) 1) := by
  obtain ⟨E,⟨e⟩,ht⟩ := ht
  exact vanish_of_transport e gx ht hs

variable [ConnectedSpace X] [ConnectedSpace Y]

theorem vanish_near_of_transport
    (flat : SpaceBundle.Flat.definition_2_123 A.object (IntrinsicNormal.normal hi bx by').sheaf 1)
    (nt : ∀ d : ℕ, 0 < d → d • Line.cl (IntrinsicNormal.normal hi bx by') ≠ 0) :
    ∀ᶠ a in 𝓝 (0 : Space gx), GaugeTransport hi by' gx hx a →
      Subsingleton (Serre.Group AX
        (K (FlatPicard.realize AX (gauge gx hx a)).sheaf (IdealSequence.sheaf i)) 1) := by
  filter_upwards [solvable_near hi by' gx hx flat nt] with a hs
  exact fun ht => vanish_of_gauge hi by' gx hx a ht hs

end
end KT3.CI.CLPT
#print axioms KT3.CI.CLPT.vanish_of_gauge
#print axioms KT3.CI.CLPT.vanish_near_of_transport
