# Withdrawn separate CPU and callback-directory layout draft

Both702/703 failed at the kernel memory limit in `occupied_eq`;exact inputs
and terminal artifacts are archived. No complete source/type/axiom pass or
proof credit is claimed. This layout is not adopted in the pipeline:the
actual callback already uses98 directory words plus a control header,and
the separate49-word layout below does not establish their preservation.
See `../R11_FINITE_LAYOUT_COMPOSITION_REVIEW_2026-10-29.md`.
The corrected next component is `../R11_native_cpu_storage_drafts_2026-10-29`.

The following describes the historical,uncompiled separate candidate only.

Uncompiled candidate. It uses the actual85-register native caller and
49-entry callback inventory,not an assumed register count or fitting
contract. The already-built catalogue has capacity minus one operations;
its six-word slack plus the reserved128 words gives134 words,exactly
85+49. Addresses and directory payloads use the same existing common-word
layout and budget;no width or runtime definition is changed.

Targets:derived enumeration bounds/injectivity,exact occupied interval,
no wrap,disjoint CPU/directory/code/old regions,and typed actual payloads.
Construction,instruction-level read/write simulation,persistence through
the actual pipeline,cold source/code ownership,allocation/lifetimes and
total RAM remain outstanding. This layout alone closes no full-paper or
whole-R11 gate. No compilation or proof credit is claimed.
