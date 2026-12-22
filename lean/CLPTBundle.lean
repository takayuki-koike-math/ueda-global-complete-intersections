import CLPTBundleFrame
import EmbeddingEstimate

/-! # The two dual frame systems for the twisted Dolbeault comparison

The line bundle is recovered from the tensor sheaf itself. Taking the
dual inverts its transition functions. The quotient of the two dual
transition functions is therefore the inverse of the character frame
transition, also on patches meeting the hypersurface.
-/
open CategoryTheory TopologicalSpace
open ANNS.ChapterII ANNS.ChapterII.Ringed Descent Descent.Frame RankDescent
open ANNS.ChapterIII ANNS.ChapterIII.ComplexGeometry HolBundle
open KT3.CanonicalDual KT3.IdealSequence KT3.LaurentFamily
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 8000
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 65536

namespace KT3.CI.CLPT
noncomputable section
variable {X Y : TopCat.{0}} {AX : Atlas X} {A : Atlas Y} {U V T : Opens X} {x : X}
    {M : Modules.Mod AX.object.space.toRingedSpace}

namespace BundleFrame

def dual (E : HolBundle.Object AX 1) (e : M ≅ E.sheaf) (r : Frame M U) :
    (dualPresentation E).Frame U :=
  hol (Line.dual E) (move (Presentation.Dual.iso E.data) (dualFrame (move e.symm r)))

theorem dual_change (E : HolBundle.Object AX 1) (e : M ≅ E.sheaf)
    (r : Frame M U) (s : Frame M V) (hx : x ∈ U) (hy : x ∈ V) :
    (dual E e r).read x ((dual E e s).write x (Pi.single 0 1)) 0 = ratio s r x := by
  let z : ↥(U ⊓ V) := ⟨x,hx,hy⟩
  unfold dual
  rw [change _ _ _ hx hy, ratio_val _ _ z,move_coeff,dualFrame_coeff,move_coeff]
  exact (ratio_on s r inf_le_right inf_le_left z).symm

theorem ratio_reverse (r : Frame M U) (s : Frame M V) (hx : x ∈ U) (hy : x ∈ V) :
    ratio s r x = (ratio r s x)⁻¹ := by
  let z : ↥(U ⊓ V) := ⟨x,hx,hy⟩
  apply eq_inv_of_mul_eq_one_left
  rw [ratio_on s r inf_le_right inf_le_left z,ratio_val r s z,← map_mul,coeff_inv,map_one]

end BundleFrame

variable [T2Space X] [SecondCountableTopology X]
    {i : A.object ⟶ AX.object} {q : ℕ}
    (hi : ClosedEmbedding.Presentation i) (bx : AX.Pure (q+1+1)) (by' : A.Pure (q+1))
    (F : HolBundle.Object AX 1)

def BundleLine : HolBundle.Object AX 1 :=
  Gluing.ofModule (A := AX) (Framing.invertible_tensor F.rank (rank_one hi bx by'))

def bundleIso : K F.sheaf (sheaf i) ≅ (BundleLine hi bx by' F).sheaf :=
  Gluing.sectionIso (A := AX) (Framing.invertible_tensor F.rank (rank_one hi bx by'))

def originalFrame (r : Frame (sheaf i) U) :
    (dualPresentation (idealLine hi bx by')).Frame U :=
  BundleFrame.dual _ (idealLineIso hi bx by') r

def twistedFrame (f : Frame F.sheaf U) (r : Frame (sheaf i) U) :
    (dualPresentation (BundleLine hi bx by' F)).Frame U :=
  BundleFrame.dual _ (bundleIso hi bx by' F) (kFrame (rank_one hi bx by').finite f r)

theorem twisted_change (f : Frame F.sheaf U) (r : Frame (sheaf i) U)
    (f' : Frame F.sheaf V) (r' : Frame (sheaf i) V) (hx : x ∈ U) (hy : x ∈ V) :
    (twistedFrame hi bx by' F f r).read x
      ((twistedFrame hi bx by' F f' r').write x (Pi.single 0 1)) 0 =
    (originalFrame hi bx by' r).read x
      ((originalFrame hi bx by' r').write x (Pi.single 0 1)) 0 * (ratio f f' x)⁻¹ := by
  unfold twistedFrame originalFrame
  rw [BundleFrame.dual_change _ _ _ _ hx hy,BundleFrame.dual_change _ _ _ _ hx hy,
    ← BundleFrame.ratio_reverse f f' hx hy]
  let z : ↥(V ⊓ U) := ⟨x,hy,hx⟩
  rw [ratio_val _ _ z,kCoeff,map_mul,ratio_val r' r z,ratio_val f' f z,mul_comm]

end
end KT3.CI.CLPT
#print axioms KT3.CI.CLPT.BundleFrame.dual_change
#print axioms KT3.CI.CLPT.BundleFrame.ratio_reverse
#print axioms KT3.CI.CLPT.bundleIso
#print axioms KT3.CI.CLPT.twisted_change
