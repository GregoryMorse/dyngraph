module
public import WordHashDenseBank
public import WordCertificateBackend

@[expose] public section


set_option autoImplicit false

namespace DynamicLexBFS.WordHashBoundedMap
open WordHashLookupPacket

def view {width : Nat} (records : List (WordHashGlobalBuild.Entry width)) : Nat → Option Nat :=
  WordHashBucketLookup.lookup (WordHashLogicalRecords.logical records)

def putRecords {width : Nat} (records : List (WordHashGlobalBuild.Entry width))
    (key value : Word width) : List (WordHashGlobalBuild.Entry width) :=
  match view records key.val with
  | none => (key,value)::records
  | some _ => records.map (WordHashTypedValue.replace key value)

theorem outside (width : Nat) (records : List (WordHashGlobalBuild.Entry width))
    (query : Nat) (hq : 2^width ≤ query) : view records query = none := by
  induction records with
  | nil => rfl
  | cons entry rest ih =>
    have hb := entry.1.isLt
    have he : entry.1.val ≠ query := by omega
    simpa only [view,WordHashLogicalRecords.logical,List.map_cons,
      WordHashBucketLookup.lookup,he,ite_false] using ih

theorem put_effect (width : Nat) (records : List (WordHashGlobalBuild.Entry width))
    (key value : Word width) (query : Nat) :
    view (putRecords records key value) query =
      CertificateCellMap.put (view records) key.val (some value.val) query := by
  cases ha : view records key.val with
  | none =>
    rw [putRecords,ha]
    change (if key.val = query then some value.val else view records query) =
      (if query = key.val then some value.val else view records query)
    by_cases he : query = key.val
    · simp only [he,ite_true]
    · have hr : key.val ≠ query := Ne.symm he
      simp only [he,hr,ite_false]
  | some previous =>
    rw [putRecords,ha]
    change WordHashBucketLookup.lookup
      (WordHashLogicalRecords.logical (records.map (WordHashTypedValue.replace key value))) query =
      (if query = key.val then some value.val else view records query)
    rw [WordHashTypedValue.logical,WordHashChainValue.lookup]
    by_cases he : query = key.val
    · subst query
      rw [show WordHashBucketLookup.lookup (WordHashLogicalRecords.logical records) key.val = some previous from ha]
      simp only [Option.map_some,ite_true]
    · simp only [he,ite_false]
      change (view records query).map (fun previous => previous) = view records query
      cases view records query <;> rfl

theorem no_unbounded_certificate_backend {α δ : Type} [DecidableEq α]
    (backend : WordCertificateBackend.Backend α δ) (bound : Nat)
    (hfinite : ∀ world key, bound ≤ key → (backend.contents world).cell key = none)
    (world : δ) : False := by
  have h := congrArg (fun content : WordCertificateBackend.Contents α => content.cell bound)
    (backend.cell_set world bound (some 0))
  rw [hfinite (backend.cellSet world bound (some 0)) bound (Nat.le_refl bound)] at h
  simp only [CertificateCellMap.put,ite_true] at h
  cases h

end DynamicLexBFS.WordHashBoundedMap
