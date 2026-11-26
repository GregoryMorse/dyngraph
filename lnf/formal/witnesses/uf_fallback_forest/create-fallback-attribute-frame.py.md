from pathlib import Path
f=Path('lnf/formal/LNF/Reducible');old=(f/'SourceRebuildOldTreeAttributes.lean').read_text()
helpers=old[old.index('private def PointFrame'):old.index('private theorem constructor_point')]
r=old[old.index('theorem sourceUfRebuild_oldTreeAttributeFrame'):old.index('\nend LNF.Reducible.DfsD3')]
r=r.replace('sourceUfRebuild_oldTreeAttributeFrame','sourceUfRebuild_existingAttributeFrame').replace('{order : Option Nat}', '{role : StorageRole} {order : Option Nat}').replace('some .treeAttributes','some role')
r=r.replace('    (callerOwned : before.owners self = some (.privateStorage token))','    (different : address ≠ self)')
r=r.replace('  have different : address ≠ self := storage_roles_separate _ address self _ _ owned callerOwned (by simp)\n','')
r=r.replace('intervals reverse address token : Nat','intervals reverse address : Nat')
s=(f/'SourceUfFallbackChildReceiver.lean').read_text();a=s[s.index('theorem sourceUfFallbackFailure_oldTreeAttributeFrame'):s.index('theorem sourceUfFallbackReject_restoreChild_receiver')]
a=a.replace('sourceUfFallbackFailure_oldTreeAttributeFrame','sourceUfFallbackFailure_existingAttributeFrame').replace('{mode : Option Nat}', '{role : StorageRole} {mode : Option Nat}').replace('some .treeAttributes','some role')
a=a.replace('    (callerOwned :','    (different : address ≠ self)\n    (callerOwned :')
a=a.replace('sourceUfRebuild_oldTreeAttributeFrame live registry typed owned callerOwned dfs','sourceUfRebuild_existingAttributeFrame live registry typed owned different dfs')
(f/'SourceUfFallbackAttributeFrame.lean').write_text('''import LNF.Reducible.SourceUfFallbackSequenceMemory

/-! Existing owned native attributes outside the caller survive rebuild and
    interrupted sweep. This is the original lp receiver dependency, with native
    address separation and no desired AFTER observation. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

'''+helpers+r+'\n'+a+'\nend LNF.Reducible.DfsD3\n')
