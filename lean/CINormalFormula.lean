import CINormalExact
import IntrinsicNormalQuotient
import MainLinearization

/-! # The normal bundle formula following Theorem 1.1

The normal fibers are the quotients of the ambient tangent fibers by the
image of the derivative of the embedding. The isomorphism with copies of
the restricted line sends the class of a vector to the differential of the
defining tuple evaluated on that vector. -/
open CategoryTheory TopologicalSpace Filter Set Function
open ANNS.ChapterII ANNS.ChapterII.Ringed Descent Descent.Frame
open ANNS.ChapterIII ANNS.ChapterIII.ComplexGeometry HolBundle
open ANNS.ChapterIII.ComplexTangent
open scoped Topology Classical
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 7600
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 230000
set_option synthInstance.maxSize 65536

namespace KT3.CI.Normal
noncomputable section
variable {X Y : TopCat.{0}} {AX : Atlas X} {A : Atlas Y}
    {i : A.object ⟶ AX.object} {N n r : ℕ}
    {M : Modules.Mod AX.object.space.toRingedSpace} {s : Fin r → Frame.sec M ⊤}
    {bx : AX.Pure N} {L : HolBundle.Object AX 1}

open AnalyticGeometry.Adjunction Atlas
open CLPT.BundleFrame

abbrev fiber (i : A.object ⟶ AX.object) (bx : AX.Pure N) (by' : A.Pure n) (y : Y) :=
  (TA bx).V (i.val.base y) ⧸ LinearMap.range (inclusionMap bx by' i.val.base y)

abbrev project (i : A.object ⟶ AX.object) (bx : AX.Pure N) (by' : A.Pure n) (y : Y) :
    (TA bx).V (i.val.base y) →ₗ[ℂ] fiber i bx by' y :=
  (LinearMap.range (inclusionMap bx by' i.val.base y)).mkQ

variable (e : M ≅ L.sheaf) (by' : A.Pure n) (hi : ClosedEmbedding.Presentation i)
    (tr : Transverse i bx s) (hz : NoOtherZeros i s)
local notation "D" => differential e i bx s
local notation "T" => inclusionMap bx by' i.val.base
local notation "E" => TA by'
local notation "F" => ambient i bx
local notation "G" => copies (restricted i L) r

def quotientIso (y : Y) : fiber i bx by' y ≃ₗ[ℂ] (Fin r → L.V (i.val.base y)) :=
  HolomorphicQuotient.identify E F G T D (kernel_eq e by' hi tr hz) (onto e tr) y

theorem quotientIso_apply (y : Y) (v : (TA bx).V (i.val.base y)) :
    quotientIso e by' hi tr hz y (project i bx by' y v) = D y v := rfl

def normal : HolBundle.Object A r :=
  HolomorphicQuotient.quotient E F G T D (kernel_eq e by' hi tr hz) (onto e tr)

def normalIso : (normal e by' hi tr hz).data.Iso (G).data :=
  HolomorphicQuotient.iso E F G T D (kernel_eq e by' hi tr hz) (onto e tr)

theorem project_holomorphic :
    (F).data.IsMap (normal e by' hi tr hz).data (project i bx by') :=
  HolomorphicQuotient.holomorphic E F G T D (kernel_eq e by' hi tr hz) (onto e tr)
    (differential_holomorphic e tr)

include hi in
theorem normal_sequence (y : Y) :
    Injective (T y) ∧ Function.Exact (T y) (project i bx by' y) ∧
      Surjective (project i bx by' y) :=
  ⟨inclusion_injective bx by' i.val.base (ResidueStalks.immersion hi) y,
    HolomorphicQuotient.exact_projection E F T y⟩

/-- Both assertions immediately after Theorem 1.1, for any presentation of L. -/
theorem normal_formula [Nonempty Y] :
    N = n+r ∧ HolBundle.Isomorphic (normal e by' hi tr hz) (copies (restricted i L) r) :=
  ⟨dimension by' hi tr hz,⟨normalIso e by' hi tr hz⟩⟩

end
end KT3.CI.Normal

namespace KT3.CI

open AnalyticGeometry KT3.LaurentFamily

variable {X Y : TopCat.{0}} {AX : Atlas X} {A : Atlas Y}
    {i : A.object ⟶ AX.object} {N q r : ℕ}
    [T2Space X] [SecondCountableTopology X] [CompactSpace X] [ConnectedSpace X]
    [ConnectedSpace Y] {M : Modules.Mod AX.object.space.toRingedSpace}
    {s : Fin (r+1) → Frame.sec M ⊤} {bx : AX.Pure N}

/-- Theorem 1.1, with independent dimensions for X and Y. -/
theorem main_linearization_of_transverse
    (by' : A.Pure (q+1)) (tr : Normal.Transverse i bx s)
    (hi : ClosedEmbedding.Presentation i) (hM : Modules.Invertible M) (hz : NoOtherZeros i s)
    (flat : SpaceBundle.Flat.definition_2_123 A.object (FlatIdeal.pull i M) 1)
    (hinf : InfiniteType i s) (gx : Fundamental.Metric bx) (hk : gx.Kahler) :
    ∃ V : Opens X, (∀ p, i.val.base p ∈ V) ∧ FlatOn M V := by
  have hd := Normal.dimension by' hi tr hz
  subst N
  exact main_linearization by' (bx := bx) tr hi hM hz flat hinf gx hk

end KT3.CI
#print axioms KT3.CI.Normal.quotientIso_apply
#print axioms KT3.CI.Normal.normalIso
#print axioms KT3.CI.Normal.project_holomorphic
#print axioms KT3.CI.Normal.normal_sequence
#print axioms KT3.CI.Normal.normal_formula
#print axioms KT3.CI.main_linearization_of_transverse
