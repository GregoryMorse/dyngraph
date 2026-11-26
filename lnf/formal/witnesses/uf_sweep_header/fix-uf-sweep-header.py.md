from pathlib import Path
p=Path('lnf/formal/LNF/Reducible/SourceUfSweepHeader.lean');s=p.read_text()
o=Path('lnf/formal/LNF/Reducible/SourceOfflineTarjanLoop.lean').read_text()
parts=[o[o.index('inductive SourceOfflineEnqueueRun'):o.index('inductive SourceOfflineSeedRun')],o[o.index('inductive SourceOfflinePredScanRun'):o.index('inductive SourceOfflineUnionListRun')]]
common='\n'.join(parts)
for a,b in [('SourceOfflineEnqueueRun','SourceUfSweepEnqueueRun'),('SourceOfflinePredScanRun','SourceUfSweepPredScanRun'),('SourceOfflineWorkLoopRun','SourceUfSweepWorkLoopRun'),('sourceOfflineEnqueueGuard','sourceUfSweepEnqueueGuard'),('sourceOfflineEnqueueRun_memory','ufSweepEnqueue_memory'),('sourceOfflinePredScanRun_memory','ufSweepScan_memory'),('sourceOfflineWorkLoopRun_memory','ufSweepWork_memory')]:common=common.replace(a,b)
common=common.replace('theorem ','private theorem ')
guard='''def sourceUfSweepEnqueueGuard (heap : Heap) (body work : Nat) (prime head : Int) : Option Bool := do
  let candidate ← sourceOfflineEnqueueGuard heap body prime head
  if candidate then
    let member ← nativeIntSetContains heap (.reference work) prime
    pure (!member)
  else pure false

'''
s=s.replace('inductive SourceUfSweepSelfMarkRun',guard+common+'\ninductive SourceUfSweepSelfMarkRun',1)
s=s.replace('SourceOfflineWorkLoopRun self pred tree intervals body work head classified after accepted','SourceUfSweepWorkLoopRun self pred tree intervals body work head classified after accepted').replace('sourceOfflineWorkLoopRun_memory fifth','ufSweepWork_memory fifth')
s=s.replace('sourceOfflinePrivateMemory_allocate memory trivial allocateBody','sourceOfflinePrivateMemory_allocate (object := .set []) memory trivial allocateBody').replace('sourceOfflinePrivateMemory_allocate first.1 trivial allocateWork','sourceOfflinePrivateMemory_allocate (object := .set []) first.1 trivial allocateWork')
p.write_text(s)
