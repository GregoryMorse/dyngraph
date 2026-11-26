module
public import RootedLabeledModels

@[expose] public section
namespace ReducibleFlow.Statement

theorem census_strong_exact n : censusStrong n=strongRoot n := by
  cases n <;> rfl

theorem census_source_sink_exact n : censusSourceSink n=sourceSink n := by
  cases n with
  | zero => rfl
  | succ rest => cases rest <;> rfl

theorem census_rooted_exit_exact n : censusRootedExit n=rootedExit n := by
  cases n with
  | zero => rfl
  | succ rest => cases rest <;> rfl

theorem rooted_labeled_package : RootedLabeledSpecification := by
  constructor
  · simpa only [census_strong_exact] using program_package.strong
  · exact program_package.source
  · exact program_package.rooted
  · exact program_package.arithmetic
  · exact program_package.operands
  · exact program_package.bits
  · exact program_package.bitCost

theorem rooted_labeled_endpoints : RootedLabeledSpecification ∧
    ∃ T F, RootedSinkSpecification programmedReach T ∧ RootedExitSpecification programmedReach F := by
  obtain ⟨_,T,F,sink,pointed⟩ := executable_labeled_package
  refine ⟨rooted_labeled_package,T,F,?_,?_⟩
  · constructor
    · exact sink.empty
    · exact sink.step
    · simpa only [census_source_sink_exact] using sink.one
    · simpa only [census_source_sink_exact] using sink.two
    · simpa only [census_source_sink_exact] using sink.count
    · exact sink.above
  · constructor
    · exact pointed.empty
    · exact pointed.step
    · simpa only [census_rooted_exit_exact] using pointed.one
    · simpa only [census_rooted_exit_exact,census_strong_exact] using pointed.count
    · exact pointed.above

end ReducibleFlow.Statement
