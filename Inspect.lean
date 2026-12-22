import CINormalFormula
import Corollary12
import Corollary13Curve
import Corollary13Complete
import MainSemipositive
import DPExample21
import Lemma22
import CIFiniteType
import Lemma24Ambient
import SliceRadialFactor
import Proposition31Complete
import CanonicalReduction
import SliceCompact
import Lemma33
import Proposition41Geometric
import Lemma42
import CLPTIdeal
import PanelNormalization
import DPFlagResults

/- There are two Lean entries for Corollary 1.3. The second one
   constructs the family of transverse intersections. -/

-- Theorem 1.1
#check KT3.CI.main_linearization_of_transverse

-- Corollary 1.2
#check KT3.CI.corollary_1_2

-- Corollary 1.3
#check KT3.CI.corollary_1_3_of_curve

-- Corollary 1.3, choice of members
#check KT3.CI.corollary_1_3_complete

-- Corollary 5.1
#check KT3.CI.main_semipositive

-- Example 2.1
#check KT3.CI.example_2_1

-- Lemma 2.2
#check KT3.CI.lemma_2_2

-- Definition 2.3
#check KT3.CI.definition_2_3

-- Lemma 2.4
#check KT3.CI.lemma_2_4_ambient

-- Lemma 2.5
#check KT3.CI.Cover.common_factor

-- Proposition 3.1
#check KT3.CI.proposition_3_1_of_corollary
#check KT3.CI.proposition_3_1_complete

-- Lemma 3.2
#check KT3.CI.compact_slices

-- Lemma 3.3
#check KT3.CI.lemma_3_3

-- Proposition 4.1
#check KT3.LaurentFamily.proposition_4_1_geometric

-- Lemma 4.2
#check KT3.Laurent.before_correction
#check KT3.Laurent.after_correction
#check KT3.Laurent.overlap

-- Lemma 4.3
#check KT3.CI.CLPT.lemma_4_3

-- Lemma 4.4
#check KT3.LaurentFamily.Transverse.metric_normalized_sheaf_residue

-- Lemma 5.2
#check KT3.CI.DP.lemma_5_2

-- Proposition 5.3
#check KT3.CI.DP.proposition_5_3

-- Check that Corollary 1.2 itself supplies the canonical premise.
example : KT3.CI.CanonicalHypersurfaceAssertion := by
  intro Z Y _ _ _ _ _ B A a q ha bs by' g hk flat h
  exact KT3.CI.corollary_1_2 ha bs by' g hk flat h

-- The three main results
#print axioms KT3.CI.main_linearization_of_transverse
#print axioms KT3.CI.corollary_1_2
#print axioms KT3.CI.corollary_1_3_of_curve
#print axioms KT3.CI.corollary_1_3_complete
