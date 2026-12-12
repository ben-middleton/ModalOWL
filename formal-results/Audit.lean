import ModalEL
import Lean.Elab.Command
import Lean.Util.CollectAxioms

open Lean Elab Command

elab "#audit" n:ident : command => do
  let decl ← liftCoreM (realizeGlobalConstNoOverloadWithInfo n)
  let deps ← collectAxioms decl
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for dep in deps do
    unless allowed.contains dep do
      throwErrorAt n "{decl} depends on unexpected axiom {dep}"
  logInfo m!"{decl} uses {deps}"

#audit ModalEL.full_profile
#audit ModalEL.full_profile_ordinary
#audit ModalEL.pointed_profile_ordinary
#audit ModalEL.Pointed.subclass_test
#audit ModalEL.Pointed.instance_test
#audit ModalEL.Pointed.object_test
#audit ModalEL.Pointed.data_test
#audit ModalEL.Pointed.negative_object_test
#audit ModalEL.Pointed.negative_data_test
#audit ModalEL.Pointed.consistency_test
#audit ModalEL.Pointed.satisfiability_test
#audit ModalEL.Pointed.split_correct
#audit ModalEL.Pointed.translation_correct
#audit ModalEL.Pointed.translation_bound
#audit ModalEL.Pointed.surface_models
#audit ModalEL.Pointed.subclass_iff
#audit ModalEL.Pointed.actual_iff
#audit ModalEL.Pointed.consistency_iff
#audit ModalEL.Pointed.satisfiable_here_iff
#audit ModalEL.Pointed.membership_iff
#audit ModalEL.Pointed.necessary_here
#audit ModalEL.Pointed.diamond_mono
#audit ModalEL.Pointed.reduction
#audit ModalEL.Pointed.reduce_slots
#audit ModalEL.Pointed.query_profile
#audit ModalEL.Pointed.hierarchy_correct
#audit ModalEL.Pointed.hierarchy_calls_bound
#audit ModalEL.Pointed.Examples.actual_model
#audit ModalEL.Pointed.Examples.necessary_impossible
#audit ModalEL.Pointed.Examples.actual_only
#audit ModalEL.Pointed.Examples.owl_actual_only
#audit ModalEL.Pointed.Examples.new_object
#audit ModalEL.SingleAlphabet.export_ordinary
#audit ModalEL.verifyOWL
#audit ModalEL.normalize_correct
#audit ModalEL.normalize_size
#audit ModalEL.Source.counter_equiv
#audit ModalEL.ordinary_spec
#audit ModalEL.classifyPair_calls
#audit ModalEL.simultaneous
#audit ModalEL.closed_iff_counter
#audit ModalEL.profile_preservation
#audit ModalEL.range_condition_preserved
#audit ModalEL.export_literal_range
#audit ModalEL.equivalence_as_inclusions
#audit ModalEL.expanded_range_preserved
#audit ModalEL.export_expanded_range
#audit ModalEL.RangeExample.literal_passes
#audit ModalEL.RangeExample.expanded_fails
#audit ModalEL.RangeExample.encoding_iff
#audit ModalEL.Tag.common_spec
#audit ModalEL.range_compile
#audit ModalEL.compact_length
#audit ModalEL.oracle_transport
#audit ModalEL.atomic_lower_reduction
#audit ModalEL.hierarchy_correct
#audit ModalEL.hierarchy_calls_bound
#audit ModalEL.Frame.poss_refl
#audit ModalEL.Frame.poss_idem
#audit ModalEL.Frame.poss_nom
#audit ModalEL.Examples.keyExample_classifies
#audit ModalEL.Examples.varying_domains_counter
#audit ModalEL.Examples.constant_domains_entail
