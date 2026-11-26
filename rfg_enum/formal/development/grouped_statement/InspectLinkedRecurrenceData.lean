module
public meta import RegisteredChallengeAudit
import all LinkedRecurrenceChallenge
set_option maxHeartbeats 0

#audit_registered LinkedRecurrenceChallenge using [
  ReducibleFlow.Statement.cOrdinaryPrimitive,
  ReducibleFlow.Statement.bareEveryWordFraction
] to "linked_recurrence_data.json"
