# Mechanisation status — BB(6) holdout #168016 in Rocq (Phase 60, 2026-11-27)

Step 2 of the user-approved community sequence (reproduction ✓ Phase 22 →
**mechanisation** → submission prep ✓ Phase 24). This document maps every
component of the dependency table in `168016-proof.md` §1 to its
mechanisation status. **Nothing has been posted or submitted externally.**

Phase 25 (2026-11-25) advanced the mechanisation along the order suggested
at the end of the Phase 23 status: **TUP** (completing the five-rule
standard system, #10, and discharging the G bookkeeping, #11), **REGEN
assembled** (#17 complete), and the **right-edge entry + mirror system**
(#12, #13) in a new file `Mirror.v`.

Phase 26 (2026-11-25) completed the next block in that order: the **token
pass / Cycle Lemma Γ (#14)** and the **general β = 2 exit (#15)**, in a new
file `TokenPass.v` built on Mirror.v.

Phase 27 (2026-11-25) completed the next two blocks: **#16
re-coordinatisation** in a new file `Recoord.v` (stages 1 and 3 proved in
full; stage 2 kernel-verified at instances and carried as the explicit
hypothesis of the proved composition `RECOORD2`), **#18 the era law** in a
new file `Era.v` (the deviation-free assembly: `ENTRY_gen`, the Grind
Lemma G′ in endpoint form, `POP_CHAIN`, and `ERA_LAW` with
s₁ = 2β_E + 31 and β′ = 2β_E + 34), and the **single-block escape pieces**
of #19's re-formation in a new file `Esc.v` (`POP2` fully general, and
the probe prefix E1–E5 as `PROBE_PREFIX`).

Phase 28 (2026-11-25) mechanised **#19's deviation system** in two new
files: `Dev.v` — **every deviation step list proved for all parameters**
(PUSHX with its general-g follow-on, PX2A including the b = 2 special
form, PX2B rows b = 2..6, the CGAP2 probe and both dispatches, the
TUP2 chain k = 1, TRANS2 turns k = 1 and k = 2, and the TUP2 defect
k = 1, r₁ = 1 — the last with a **machine-corrected landing**, finding
F-3 against `phase21-derivations.md` §4, recorded there as a dated
erratum) — and `Grind.v` — the **frame-general step lists** (the five
standard rules and CGAP2 over abstract frozen prefixes), the **hybrid
word model** `hstep` of phase21 §7 with a full **soundness theorem**
(every word step is a machine run, up to `cfg_sim` for REGEN), the
**grind prefix reductions** of the G″ recursion (clean and PUSHX
deviation branches), and the **Predecessor case analysis** (`pred_cases`:
the only four producers of a PUSH-at-a=2 source, with the exact
remaining invariant obligations). Stage 2 of #16 gained further
kernel-verified instances (n = 8, 10 at B2 = 31; B2 = 15, 47 at n = 2)
but its general case remains fenced. The full non-halting theorem is
**not** yet assembled in Rocq; the remaining components are the general
stage 2 of #16, the G″ endpoint induction (with the era stack invariant)
and with it the ESC-era law, and the S/S′ side (#1–#5), each with its
obstruction and route stated below.

Phase 29 (2026-11-25) mechanised the **G″ endpoint induction and the
ESC-era law** in a new file `Grind2.v`, discharging the Phase 28
obligations (a)–(c) in the regime the ESC trajectory at a2 = 3 uses:
**(b)** the grind iteration — `hGRIND` (the word-level Grind Lemma G′,
transplanted from Era.v) composed into rounds (`grind_round`,
`GG_rounds`) over Grind.v's `grind_prefix`, giving the clean-regime
G″ endpoint `GG_clean` for **every** frame pb, a2 and carried stack P
under the floor m + 1 ≤ a2 (R = 2m + 4), plus the deviated round at
a2 = 3 (`ESC_GRIND_10`: rounds 1–2 clean, round 3 = TUP +
`hGRIND_dev`); **(c)** the post-PUSHX continuation — `hGRIND_dev`,
the deviated Grind Lemma G′ at the boundary frame a2 = t (pb = []),
whose recursion mirrors `hGRIND` with the final spine call deviated
and the base case the single PUSHX step, landing shifted by (+1, +1);
the shift is absorbed by the transfer tail, so no finite check is
needed in this regime; **(a)** the era stack invariant `grind_inv`
(the dip budget s + w ≤ 2a + 7 at B-sections, saturated exactly by
the deviated spine) with `PRED_inv` discharging `pred_cases`' two
obligations (a TUP producer at shuttle exactly 4; STGA / PX2A /
TUP2-defect producers excluded) and `PUSHX_only`, the invariant
threaded through all grind chains (`hstepsP` versions of every grind
lemma). The **ESC-era law β_next = 2β + 4 is PROVED** for
R ∈ {2, 4, 6, 8, 10} (`ESC_ERA_LAW`, via `ESC_TO_REGEN` + the
frame-general `REGEN_gen` + `ERA_TAIL` over Era.v's `ENTRY_gen`).
What remains open in #19 is exactly the **R ≥ 12 re-basing segment**
(the nested two-residue recursion inside round 4 of the ESC grind),
fenced with a precise statement below. The full non-halting theorem
is still **not** assembled in Rocq; the other remaining components
are the general stage 2 of #16 and the S/S′ side (#1–#5), as before.

Phase 30 (2026-11-25) mechanised the **general case of stage 2 of
#16** — the diagonal token pass — in a new file `DiagPass.v`,
discharging the one explicit hypothesis of `RECOORD2`. The pass is
proved for **every frozen prefix P** (`DSTAGE2`: from
`rcsec P n ((2n+3, 2)::[])`, run (Tk n) reaches cfg_sim of
`rcsec P 0 ((3, 2):: repeat (1, 2) n)`), decomposed as the documents'
descent + walk: **DESC(k)** (an A-round, a Ψ-orbit — the *descent
orbit*, whose total cost is TokenPass's `bcost k` — and a closing
RPUSH, landing at the first β = 2 section W_k) followed by
**WALK(i)** steps W_i → W_{i−1} of cost Dk (i−1) (RTDN, an RPOP
chain, RTUP, and a nested descent at the grown suffix). The descent
orbit is built by the orbit recursion
𝒟_{k+1} = T₁(𝒟_k) ⧺ join ⧺ T₂(𝒟_k) with
T₁(β; w) = (β + 1; last gap + 2) and
T₂(β; w) = (β; last gap − 2, gap 3 appended), verified numerically
against the Python word models for k ≤ 9 before formalisation. The
T₂ transport is the one place needing a source invariant (`wok`:
the bad word shape — front all ones, last gap 3 — occurs in the
descent orbits only as the final word, never as a step source);
`fchain` is the `borbit` analogue carrying `wok` at every source.
In Recoord.v, **`STAGE2_proved`** instantiates `DSTAGE2` at
`entryP B2` and **`RECOORD2_uncond`** discharges the composition:
**component #16 (two-block landing) is now fully mechanised.**
The seven kernel-verified instances remain as regression checks
(and Tk 2 = 102 agrees). Remaining components: `REBASE` (R ≥ 12),
the cross-era loop assembly, the S/S′ side (#1–#5), and #2/#3.

Phase 31 (2026-11-25) mechanised **`REBASE`** — the R ≥ 12 re-basing
segment of the ESC grind — in a new file `Grind3.v`, and extended the
ESC-era law to **every even R ≤ 40**. Two things came out of the
pre-proof model analysis. First, **finding F-4**: the Phase 29 fence's
source `HC [] 4 11 2 ((R−10, 2) :: P) 1` has an off-by-one in g0 — the
section the grind actually reaches (round 3 deviated, then its TUP) is
`HC [] 4 12 2 ((R−10, 2) :: P) 1`; the g0 = 11 section never occurs in
the grind, and the chain from it does not reach the fenced target
(`phase21_model.py` traces at R = 14, 18). The fence's target was
correct as stated. Second, the corrected segment needs **no
two-residue induction**: `hGRIND` and `hGRIND_dev` quantify over the
whole carried stack, so the second residue pair is a pure passenger —
`REBASE_core` (PUSH + TDN + TUP, then `hGRIND` 0/1/2 interleaved with
TUP, then `hGRIND_dev` 3) lands `HB [] 4 1 13 ((2, 2) :: (u, 2) :: P)`
for **every** u, and one closing `hTUP2_1` gives `REBASE` for u ≥ 3.
The segment's only PUSHX is `hGRIND_dev`'s base step, as the fence
measured. With `ESC_GRIND_BIG` (the R ≥ 12 grind up to the REBASE
source — the `ESC_GRIND_10` pattern at general R), the re-based grind
is `GG_clean` at (pb = [5], a2 = 13) for R ≤ 40; R = 14 closes by
TDN + `TAIL`, R = 12 by `REBASE_core` + `hTRANS2_2` + the POP chain;
the era-law assembly is factored as `ESC_ERA_LAW_of`.
**`ESC_ERA_LAW_31`: β_next = 2β + 4 for every even R ≤ 40.** What
remains open in #19 is the **second re-basing (R ≥ 42)**, fenced
precisely below. Remaining components: the cross-era loop assembly,
the S/S′ side (#1–#5), and #2/#3.

Phase 32 (2026-11-25) assembled the **cross-era loop** in a new
file `Loop.v`: the exit + stages 1–2 composed for an arbitrary
frozen prefix (`PASS`), the settled iteration at the trajectory
prefix (`SETTLED_ITER`: RECOORD2_uncond + ERA_LAW, β = n + 2 ↦
2n + 38, landing on a single-block entry prefix), the settled
iteration at a general two-block prefix conditional on the
explicit hypothesis `ERA_GEN` (the general-residue era law,
mechanised only at ρ = 29), the ESC iteration (`ESC_ITER`: PASS +
the definitional bridge `esc_bridge` to Esc.v's `esc_src` +
ESC_ERA_LAW_31, β ↦ 2β + 4), the first two iterations composed
in full (`TWO_ITERS`, β = n + 2 ↦ 4n + 80 for n = 2j + 3,
j ≤ 12), the abstract ascending-loop engine (`loop_chain`,
`LOOP_NONHALT`: loop_step at every entry section with β ≥ 4
implies the run from any entry section is total), and the
headline **`NONHALT_FROM_R`**: from the record configuration R,
with the formation segment kernel-verified (Finite.v), the run
is total modulo two explicit hypotheses — **H_STD** (component
#10's assembly: the standard regime from the first I-section
reaches an entry landing entry_tgt (B2 − 1) n, B2 ≥ 3, n ≥ 2)
and **H_LOOP** (loop_step at every entry section with β ≥ 4),
of which the settled instances (B2 = 31 fully; general B2
modulo ERA_GEN) and the ESC instances at R ≤ 40 are discharged
in the same file. The undischarged instances of H_LOOP are
exactly the ESC entries at R ≥ 42 (the second re-basing) and
the entry sections whose prefix is an ESC-era landing form
(iterations ≥ 3). Remaining components: H_STD (#10's assembly
and the exit dichotomy), ERA_GEN, the second re-basing, the
S/S′ side (#1–#5), and #2/#3 — each fenced below.

Phase 33 (2026-11-25) mechanised the **second re-basing** in a
new file `Grind4.v`, extending the ESC-era law to **every even
R ≤ 114** and discharging H_LOOP's ESC instances for
42 ≤ R ≤ 114 (`ESC_ITER_114` in Loop.v). Route (a) was taken
at pb = [5]: the deviated grind **`hGRIND_dev5`** mirrors
`hGRIND_dev` with base case `hPX2B5` (its landing is two-case:
t = 0 carries extras [(1,1),(1,2),(1,2)], t ≥ 1 carries
[(1,2),(1,2),(1,2)] — each level's closing POP consumes the
head pair). Route (b) was reinterpreted, not refuted: the
Phase 29 model evidence ("PUSHX = 0, min PUSH a = 3") is
literally true because the deviation at pb = [5] is PX2B5,
not PUSHX — the re-based grind DOES deviate exactly once.
After the deviated round, three POPs absorb the extras; for
R₂ ≥ 32 the grind continues with a new **even-g0 grind**
`hGRIND_even` (g0 = 2t + 4) and a **third phase** of clean
rounds at a2 = 34 (`rounds_from4`, exact floor j0 + m ≤ a2),
closing at R₃ ≤ 70. All section forms were pre-verified in an
hstep-level simulator mirroring Grind.v's 20 constructors
(validated against the proved `hGRIND_dev` / `REBASE_core` /
`GG_clean` chains). **The new fence is precise**: at
R₃ = 72 (R₂ = 104, **R = 116**) the phase-3 boundary grind at
pb = [20; 0] dips to `HC [20; 0] 0 3 2 ((1, 2)^34 :: …)`,
where **no `hstep` constructor applies** (`hPX2A` needs the
second block ≥ 1; the phase21 model agrees — its PX2A guard
fails with p = 0). Closing R ≥ 116 needs a new machine-level
deviation step list at pb = [20; 0]. Remaining components:
H_STD (#10's assembly and the exit dichotomy), ERA_GEN, the
R ≥ 116 third re-basing, the iterations ≥ 3 re-formation,
the S/S′ side (#1–#5), and #2/#3 — each fenced below.

Phase 34 (2026-11-25) discharged **H_STD** — the standard-regime
assembly, component #10's totality plus the #11 exit dichotomy —
in a new file `Std.v`. The key identifications are definitional:
`cfg_Isec` (Finite.v's formation endpoint: state C, B2 = 97,
s = 2, w = [1], G = 134) **is** the word-model section
`HC [17] 95 1 2 [] 134` (the frozen prefix `[17]` encodes the
separator 0 and the wall 1^17), and `entry_src B2 s` is
definitionally `HB [17] B2 1 s [] 2` — the unique uncovered
guard of the composed five-rule system (reexpansion-derivation
§3: a B-section with w = [1] at G = 2) is exactly the ENTRY
source. The regime from `cfg_Isec` is therefore a single
`hsteps` chain at pb = [17] (`STD_chain`): `hTDN`, one `hSTGA`
collapse, then 65 **grind/collapse cycles** (`STD_cycle`:
`hGRIND t` at floor t + 1 ≤ 95 followed by `hSTGA`; G falls
134 → 2 over 66 Stage A firings in all), then the final
`hGRIND 65`, landing on `HB [17] 95 1 136 [] 2` =
`entry_src 95 136`; Mirror.v's `ENTRY` closes to
`entry_tgt 95 136`. **`H_STD_proved`**: H_STD holds with
(B2, n) = (96, 136), and **`NONHALT_FROM_R_std`** restates
the headline assembly with H_STD discharged — non-halting
from `cfg_R` now rests on the single hypothesis H_LOOP.
The general pattern is `STD_reach_entry` (any empty-stack
I-C-section with even G = 2k + 6 ≥ 6 at a frame A ≥ k + 2
reaches the w = [1] B-section at G = 2). The chain was
pre-verified on the real machine (`rocq/std_verify.py`):
from `cfg_Isec` the first 15 macro boundaries are hit in
order (TDN delta exactly 6, every Stage A delta exactly
2s + 6, GRIND deltas 26/70/162/350/730/1494), and the same
assembly at G0 ∈ {6, 8, 10} runs end-to-end through ENTRY
to `entry_tgt 95 (G0 + 2)`. Scope note: H_STD is discharged
by exhibiting the trajectory's concrete chain; the general
I⁺-preservation induction over *arbitrary* standard-rule
sequences is not separately formalised and is no longer
load-bearing. Remaining components: ERA_GEN, the third
re-basing (R ≥ 116), the iterations ≥ 3 re-formation, the
S/S′ side (#1–#5), and #2/#3 — each fenced below.

Phase 35 (2026-11-25) proved **ERA_GEN** — the
general-residue era law — on its exact domain, in a new
file `EraGen.v`, and discharged the general settled
iteration on that domain in Loop.v. `ERA_GEN_proved` is
Loop.v's `ERA_GEN` statement proved for **every odd ρ
with 1 ≤ ρ ≤ 33** (and every era parameter m ≥ 1): the
assembly is ERA_LAW's with ρ = 2t + 1 substituted —
absorption by `GRIND` at t − 1 (for ρ = 1, t = 0, the
absorption is a single `TDN`), `POP_CHAIN` with
s₁ = ρ + 2m + 2, `REGEN`, the Stage-A era with invariant
s + G = ρ + 2m + 5 over J = t + m cycles, and `ENTRY_gen`
landing at rcsec argument ρ + 2m + 3 (β′ = ρ + 2m + 5).
Both domain bounds are exact and both fences were
pre-verified on the real machine
(`rocq/era_gen_verify.py`): the full predicted boundary
sequence is hit in order, with REGEN / TDN / Stage A /
ENTRY deltas equal to the proved costs, at (ρ, m) =
(29, 2) (the ERA_LAW control), (27, 1), (27, 2), (31, 1),
(31, 2), (33, 1) (floors at equality) and (1, 2)
(absorption = TDN, delta 6); while at (35, 1) and
(30, 1) the absorption landing is **never** reached in
20,000,000 steps. ρ ≥ 35 (odd) exceeds the residue
grind's floor at the fixed frame a2 = 16 (dip
(ρ − 1)/2 > 16); ρ even is obstructed twice over —
Lemma G′ is odd-only (the absorption itself diverges)
and the era's G parity is load-bearing (G₀ = s₁ − 1 must
be even for the Stage-A era to land on the G = 2 entry
source). In Loop.v, **`SETTLED_ITER_GEN_odd`** now
discharges the general settled iteration unconditionally
for odd B2 with 3 ≤ B2 ≤ 35 (ρ = B2 − 2); the conditional
`SETTLED_ITER_GEN` remains for even B2 and B2 ≥ 37, which
are thereby H_LOOP's remaining settled instances (they
arise only inside the iterations ≥ 3 re-formation).
Remaining components: the third re-basing (R ≥ 116), the
iterations ≥ 3 re-formation, the S/S′ side (#1–#5), and
#2/#3 — each fenced below.

Phase 36 (2026-11-25) attacked the **third re-basing
(R ≥ 116)** and closed its dip bottom. The Phase 33 fence
was the single section with no `hstep` constructor:
`HC [20; 0] 0 3 2 ((1, 2)^34 :: (2, 2) :: Pe) 1`, the
bottom of the phase-3 boundary grind (grind 34 at
a2 = 34, R = 116). By direct zipper tracing (the
Phase-28 method; `rocq/hsim36.py`), the dispatch there
is a new deviation step list **`PX2A0`**: for every
b ≥ 5, `HC [b; 0] 0 3 2 P G` runs in b + 32 steps to
`HB [0] 3 1 2 ((b − 4, 2) :: (1, 1) :: (1, 2) ::
(1, 2) :: P) G` — `PX2A_chunkA` at p = 0 and its F-sweep
verbatim, then a fixed 23-step tail (the sweep overshoots
into the blank past the empty block). It is proved in
Dev.v for all b ≥ 5 (b = S (S (S (S (S b′′)))), all
stacks P and all G), added to the word model as
constructor **`hPX2A0`** with its `hstep_sound` case,
and instantiated at the fence shape itself
(`PX2A0_dip34`, Grind5.v). The unwind of that grind then
runs the (16, 2) grind at (pb = [0], a2 = 3), whose own
boundary round (grind 3 at frame 3) dips to
`HC [0] 0 3 2` — a second new step list **`PX2B0`**
(20 steps to `HB [] 0 1 5 ((1, 2) :: P) G`, proved in
Dev.v, constructor **`hPX2B0`**) — and the boundary
grind at pb = [0] is now a proved induction
**`hGRIND_dev0`** (Grind5.v): the `hGRIND_dev` recursion
with base case `hPX2B0` + `hPOP`, landing
`HB [] (t + 1) 1 (2t + 7) P G`. What did **not** close:
the deviated grind at pb = [20; 0] has no uniform
landing of `hGRIND_dev` type — its base case consumes
the prefix and leaves the residue pair (16, 2) — so the
R = 116 endpoint (and with it any new `ESC_ERA_LAW` /
`ESC_ITER` instance) still requires assembling the
merged unwind; that is the Phase 37 fence, stated
precisely in “Remaining components”. No H_LOOP instance
is newly discharged in Loop.v. All forms were
pre-verified against the machine: PX2A0 at
b ∈ {5, 6, 7, 8, 10, 12, 16, 20, 24, 30} plus stack/G
variations (first landing at cost b + 32, no
intermediate section), PX2B0 at five stack/G points,
word/machine boundary agreement for the deviated
grinds at t = 1, 2 (154 / 178 word steps, 1877 / 2161
machine steps, every boundary recognised), and
`hGRIND_dev0` rule counts 2, 6, 14, 30, 62 = 2^(t+2) − 2
at t = 0..4 (exactly one PX2B0, no PUSHX).

Phase 37 (2026-11-25) assembled the **merged unwind**
and closed the ESC-era law through **R ≤ 268** (new
file `rocq/Grind6.v`, 867 lines). The R = 116 endpoint
is an explicit chain, not a uniform grind lemma: the
phase-3 prefix is BIG2's (ESC_GRIND_BIG, REBASE,
grind_prefix, 12 clean rounds, round13_dev5, pop3_12,
TUP, hGRIND_even 15, TUP2_1, TDN), then 34 phase-3
rounds at ([20; 0], 34) via the new general-residue
helper **`rounds_from4g`**, the final round's TUP, the
descent of the [20; 0] grind (**`DEV20_DESCEND`**: the
PUSH/TDN/TUP/loop part of hGRIND_dev's recursion at
pb = [20; 0], by induction on the spine), `hPX2A0` at
the dip, and the merged (16, 2) grind at ([0], 3)
(**`GRIND16_MID`**, over an arbitrary carried rest:
segments A–E — TUP + grind_prefix + clean rounds 1–2,
TUP + `hGRIND_dev0` 3, a second G″ grind, TUP +
`hGRIND_dev` 3, TUP2_1 + TDN — then TRANS2_1 over the
spine head and a POP chain via the new
**`pop_chain_h_app`**), landing
`HB [14; 5] 41 1 75 ((2m − 68, 2) :: Pe)` for
R = 2m + 46, m ≥ 35 (**`PHASE3_DEEP`**). The finishes:
m = 35 is TAIL itself (**`ESC_TO_REGEN_116`**, landing
pb = [42; 14; 5], a = β + 75); m = 36 runs TUP +
hGRIND_even 35 + TRANS2_2 + pop_chain_h
(**`ESC_TO_REGEN_118`**, phase 4); m = 37 runs TUP +
hGRIND_even 35 + TUP2_1 + TDN + TAIL
(**`ESC_TO_REGEN_120`**); 38 ≤ m ≤ 111 continues with
rounds at ([41; 14; 5], 74), TUP, a final clean
hGRIND (m − 38) and TAIL (**`ESC_TO_REGEN_BIG3`**,
phase 5). Hence **`ESC_ERA_LAW_37`** (R ∈ {116, 118,
120} ∪ {2m + 46 : 38 ≤ m ≤ 111}) and the combined
**`ESC_ERA_LAW_268`**: β_next = 2β + 4 for **every
even R ≤ 268**. In Loop.v, **`ESC_ITER_268`** /
**`ESC_ITER_268_step`** discharge H_LOOP's ESC
instances for 116 ≤ R ≤ 268. The new fence is at
**m ≥ 112 (R ≥ 270)**: phase 5's final grind
(t = m − 38 at frame 74, pb = [41; 14; 5]) reaches its
floor (m − 37 ≤ 74 fails), i.e. the grind becomes a
boundary (deviated) grind at a three-block prefix — a
phase-6 deviation whose dip bottom has not been
derived. All forms pre-verified in `rocq/hsim37.py`:
GRIND16_TAIL word boundaries at (spine, β) ∈ {(0, 2),
(2, 2), (3, 3), (5, 2)}, word/machine boundary
agreement at (2, 2) (131 rules, 1,598 machine steps),
DEV20_DESCEND boundaries at t = 1, 2, 3, a
rounds_from4g analogue, and frame-10 analogues of the
phase-4 and phase-5 finishes. Clean rebuild: all
twenty files compile; every Print Assumptions audit
“Closed under the global context”.

Phase 38 (2026-11-25) discharged the phase-6 fence
(new file **Grind7.v**, 992 lines). At m ≥ 112,
phase 5's finish breaks twice over: the rounds at
([41; 14; 5], 74) admit at most 74 rounds, and the
final grind (t = m − 38 at frame 74) is over-floor.
Taking the maximal 74 clean rounds leaves the final
grind at exactly t = 74 = a2 over the passenger
residue ((2m − 222, 2) :: Pe). The dip bottom of
that boundary grind is **not a new dispatch case**:
two new general lemmas carry the descent.
**`LOOPN`** is the truncated loop (cnt iterations of
hGRIND i + hTUP, the partial form of hGRIND's
internal countdown), and **`DIPDESC`** is the
boundary descent itself: for every t and every
prefix pb, the grind at t = a2 descends to the dip
HC pb 0 3 2 with the stack grown by (1, 2)^t —
no floor hypothesis, the recursion's own fixed
point (each level's loop is frame-truncated by
exactly the amount that grinds its pushed pair to
(1, 2)). The dip at [41; 14; 5] then fires the
existing **`hPX2A`** (Dev.v, cost 52), landing at
HC [5] 13 39 2 with the stack grown by the
dispatch's three pairs. The continuation is the
([5], 13) grind at g0 = 39 over an arbitrary
carried rest (**`GRIND39_MID`**): PUSH/TDN/TUP +
LOOPN 12 + DIPDESC 12 to its own dip, hPX2B5, a
15-POP run, hTUP, hGRIND_even 14, hTUP2_1,
grind_prefix, two clean rounds and a POP chain
over the spine, landing at
HB [19; 0] (36 + n) 1 (17 + 2n) Rest for spine
length n (here n = 74: HB [19; 0] 110 1 165).
Finishes (**`PHASE6_PREFIX`**, **`PHASE6_TO_MID`**):
m = 112 (R = 270) is TAIL at that landing
(**`ESC_TO_REGEN_112`**); m = 113 (R = 272) runs
one transitional round (TUP + hGRIND_even 80) and
closes with the TRANS2_2 tail (**`TAIL2`**,
**`ESC_TO_REGEN_113`**); m = 114 (R = 274) runs the
transitional round and TAIL
(**`ESC_TO_REGEN_114`**); 115 ≤ m ≤ 278 continues
with rounds at the new frame ([110; 19; 0], 164),
a final clean grind and TAIL
(**`ESC_TO_REGEN_BIG6`**). Hence
**`ESC_ERA_LAW_38`** (R ∈ {270, 272, 274} ∪
{2m + 46 : 115 ≤ m ≤ 278}) and the combined
**`ESC_ERA_LAW_602`**: β_next = 2β + 4 for **every
even R ≤ 602**. In Loop.v, **`ESC_ITER_602`** /
**`ESC_ITER_602_step`** discharge H_LOOP's ESC
instances for 270 ≤ R ≤ 602. The new fence is at
**m ≥ 279 (R ≥ 604)**: at the new frame
([110; 19; 0], 164) the rounds (count m − 115 ≤ 164)
and the final grind (t = m − 115, floor t + 1 ≤ 164)
both bind; the final grind at t = a2 would again be
a DIPDESC descent whose dip at [110; 19; 0] fires
hPX2A into a phase-7 continuation.
**General-induction verdict (assessed this phase):**
the phase recursion does not close by induction on
phase depth in the current lemma vocabulary.
DIPDESC, LOOPN and hGRIND_even are general, but
each phase's continuation is determined by (i)
which dip dispatch fires — a finite case split on
the literal first two prefix blocks (hPX2A here;
hPX2A0 / hPX2B0..6 / hPUSHX elsewhere, with
mutually different landing shapes) — and (ii) the
landing frame and grind parameters, which are
arithmetic accidents of the specific prefix values
(here blocks 41 and 14 give frame 13 and g0 = 39,
whose continuation decomposes as LOOPN 12 +
DIPDESC 12 + hGRIND_even 14). A general closure
would be a totality/landing theorem for the
deviation-inclusive grind relation over arbitrary
prefixes — a strictly larger theorem than any
single phase. Each phase is therefore a finite
extension; this one reaches R ≤ 602. All forms
pre-verified in `rocq/hsim38.py`: DIPDESC and
LOOPN word boundaries at small parameters,
GRIND39 word boundaries at (spine, β) ∈ {(0, 2),
(2, 2), (3, 3)} (98,338 rules) with word/machine
boundary agreement at (0, 2) (1,180,078 machine
steps), shrunk analogues of the m = 113 / m = 114 /
transitional / BIG6 finishes, and the hPX2A
dispatch at the phase-6 dip shape. Clean rebuild:
all twenty-one files compile; every Print
Assumptions audit “Closed under the global
context”.

Phase 39 (2026-11-25) switched fronts to the
**settled side of H_LOOP**: the settled entries at
even B2 and at B2 ≥ 37, the complement of
ERA_GEN's proved domain (Phase 35: odd ρ = B2 − 2,
1 ≤ ρ ≤ 33). New file **EraEven.v**: the **even
era law** is PROVED for every even residue
ρ = 2k + 2 ≤ 34 (k ≤ 16 at the era frame) and
every m ≥ 1 (`ERA_GEN_even`), and Loop.v's
**`SETTLED_ITER_GEN_even`** / `_step` discharge
the settled iteration unconditionally for **even
B2 with 4 ≤ B2 ≤ 36**: β = n + 2 ↦ **β′ = 2n + 8
= 2β + 4** — independent of B2, the same closed
form as the ESC era law. With Phase 35's odd
case, **the settled iteration is now unconditional
for every B2 with 3 ≤ B2 ≤ 36**; only B2 ≥ 37
remains on the conditional `SETTLED_ITER_GEN`.

Why the odd proof stops where it does, and what
generalises: the era frame a2 = 16 is fixed by
`RECOORD2_uncond`'s stage-3 landing for every
two-block prefix, and ERA_GEN's shape is
parity-bound twice over — the absorption is
Lemma G′ (odd gaps only), and the Stage-A era
needs G₀ even, which the odd script gets from
s₁ = ρ + 2m + 2 odd. At an even residue neither
ingredient survives, but the machine supplies a
different mechanism (derived from the machine,
pre-verified in `rocq/era_even_verify.py` — full
boundary sequences with exact cost deltas at
(ρ, m) = (2, 1), (2, 4), (4, 4), (6, 3), (10, 2),
(28, 5), (30, 4), (34, 4), the last a
1,573,191-step era): the absorption's descent
mirrors G′ until the residue pair reaches **gap
2**, where neither POP (gap 1) nor TUP (gap ≥ 3)
applies; what fires is the TUP-prefix excursion
itself (`Esc.gtup_prefix`), a **frame rotation**:
the shuttle becomes the new near block, the old
block rotates behind a 0, and the pair is
consumed. The absorption (`EVEN_GRIND`, floor
k ≤ a2 — at k = a2 the deepest PUSH lands on an
a2 = 0 C-section, which POP, not PUSH, consumes)
lands on `gbsec (0::1^16) ρ 1 2 pairs 1`: near
block exactly ρ, s still 2. Hence s₁ = 2m + 1
(the ρ went into the frame, not the shuttle),
G₀ = 2m is even unconditionally, and
β′ = 2m + 4 drops ρ entirely. The rest of the
era is frame-general already: `gPOP_CHAIN`,
`REGEN_gen`, `gTDN`, `gSTGA` and the new `gGRIND`
(the odd grind over a general frame, the mirror
of Era.GRIND) assemble exactly as in the odd
case. New lemmas in EraEven.v: `gPOP_CHAIN`,
`gGRIND`, `gROT2` (the rotation as a
section-to-section rule), `ABS2` (the ρ = 2
absorption, a 3-step excursion), `EVEN_GRIND`,
`ERA_GEN_even`.

**B2 ≥ 37 (ρ ≥ 35) is fenced, with machine
evidence** (`rocq/era_fence35_verify.py`, direct
simulation at m = 1): ρ = 35 absorbs at step
3,145,681 on `bsec 17 1 39` — the frame GREW by
one via a sub-frame edge excursion at the dip
bottom, s = ρ + 4, and the era that would follow
has G₀ odd, so the Stage-A era cannot land on
the G = 2 entry source; ρ = 37, 39, 41 absorb by
rotation on the two-block frame (38|17) with
s = ρ − 33; ρ = 36 (even) rotates to (37|17)
with s = 2; ρ = 38 and ρ = 40 show **no**
absorption landing of either form within
60,000,000 steps (ρ = 36 needed 3,145,643).
Beyond the frame the behaviour is not one
uniform family; mechanising any of it needs a
sub-frame edge-grind theory (step lists for
C-sections at a2 = 0 and their landings) that
the current lemma vocabulary does not contain.
Phase 35's negative control stands as stated
(the in-domain landing `bsec 16 1 (ρ+3)` is never
reached at ρ ≥ 35); EraGen.v's header carries a
dated Phase 39 addendum. H_LOOP's remaining
settled instances are exactly B2 ≥ 37. Clean
rebuild: all twenty-two files compile; every
Print Assumptions audit “Closed under the global
context”.

Phase 40 (2026-11-25) returned to the **ESC side of
H_LOOP**: the phase-7 entries at even R ≥ 604, the
fence left by Phase 38. New file **Grind8.v**
(1,046 lines): the **phase-7 merged unwind** is
PROVED — the ESC era law β_next = 2β + 4 now holds
for **every even R ≤ 1276** (`ESC_ERA_LAW_1276`),
and Loop.v's **`ESC_ITER_1276`** / `_step` discharge
H_LOOP's ESC instances for 604 ≤ R ≤ 1276. No new
deviation step list was needed: at the phase-7
boundary the maximal 164 clean rounds at frame
([110; 19; 0], 164) leave the final grind at
exactly t = 164 = a2 over the passenger
((2m − 556, 2) :: Pe); the descent is `DIPDESC` 164
(Phase 38's pb-general boundary lemma) and the dip
fires the existing **`hPX2A`**, landing at
HC [0] 18 108 2 over the (1, 2)^164 spine. The
continuation grind at ([0], 18), g0 = 108
(`GRIND108_MID`) is again a merged unwind whose
every dispatch already exists: stage A's LOOPN 17
is floor-exact and its dip fires hPX2B0; stage B is
the boundary even grind at pb = [] (g0 = 40 =
2·18 + 4, one past the hGRIND_even floor) resolved
as PUSH/TDN/TUP + LOOPN 17 (floor-exact, (36, 2)
ground to (2, 2)) + PUSH/TDN/TUP + LOOPN 16
(floor-exact, (33, 2) to (1, 2)) + DIPDESC 16 to
the pb = [] dip, hPUSHX, and hTUP2_1 onto frame
([19], 41); stage C closes with LOOPN 31 +
PUSH/TDN/TUP + LOOPN 30 + the clean hGRIND 30 +
POP + hTRANS2_1 + the spine POP chain, landing at
HB [42; 19] (71 + n) 1 (7 + 2n) over an arbitrary
carried rest. The finishes mirror Phase 38's:
m = 279 (R = 604) is TAIL; m = 280 (R = 606) runs
TUP + hGRIND_even 165 + the TRANS2_2 tail (TAIL2);
m = 281 (R = 608) runs the transitional round onto
frame ([235; 42; 19], 334) and TAIL; 282 ≤ m ≤ 615
continues with rounds at the new frame, a final
clean grind and TAIL (`ESC_TO_REGEN_BIG7`). All
forms were pre-verified in `rocq/hsim40.py`: the
hPX2A dispatch at the dip shape, DIPDESC at
[110; 19; 0], stages A and B as primitive word
walks at the real parameters (1,048,574 and
1,048,575 word rules; ≈1.26 × 10⁷ machine steps
each), stage C at the real frame with a shrunk
passenger, the whole parse at two shrunk analogues
with word/machine boundary agreement, and shrunk
analogues of all four finishes — ALL CHECKS PASS.
The new fence is at **m ≥ 616 (R ≥ 1278)**: at
frame ([235; 42; 19], 334) the rounds (count
m − 282 ≤ 334) and the final grind (t = m − 282,
floor t + 1 ≤ 334) both bind; the final grind at
t = a2 would again be a DIPDESC descent whose dip
at [235; 42; 19] fires hPX2A into a phase-8
continuation — the same finite-extension shape
(Phase 38's strategic verdict stands: no general
induction over phase depth exists in the current
lemma vocabulary). H_LOOP's remaining ESC
instances are exactly R ≥ 1278. Clean rebuild: all
twenty-three files compile; every Print
Assumptions audit “Closed under the global
context”.

Phase 41 (2026-11-25) attacked the **phase-8 ESC
entries** (even R ≥ 1278). New file **Grind9.v**
(502 lines), plus a new deviation step list in
Dev.v and a new word-model constructor in Grind.v.
The phase-8 shape differs from phases 6/7 in kind,
not just in length. **What is PROVED**: the
phase-8 entry is uniform in m — at frame
([235; 42; 19], 334) the rounds and the final
grind both bind for every m ≥ 616, so there are
no TAIL/TAIL2/transitional finishes; every entry
takes the maximal 334 rounds and the final grind
sits at exactly t = 334 = a2. `PHASE8_TO_MID`
(PHASE7_TRANS42 + rounds_from4g 334 + TUP +
DIPDESC 334 + the dip `hPX2A` at [235; 42; 19])
lands on the continuation source at frame
([19], 41), g0 = 233. The continuation's first
three stages are merged unwinds over arbitrary
carried rests: **stage A** (`PHASE8_STAGE_A`:
PUSH/TDN/TUP + LOOPN 40, floor-exact, + DIPDESC 40
to the dip at the single block [19]); **stage B**
(`PHASE8_STAGE_B`: TUP/TDN/TUP + LOOPN 3 +
DIPDESC 3 + the dip `hPX2B0`); **stage C**
(`PHASE8_STAGE_C`: POP×4 + TUP + the even boundary
descent + hPUSHX + POP×3 + hTUP2_1 onto frame
([5], 13)); composed as `PHASE8_TO_STAGE_D`. Two
genuinely general additions were needed, unlike
Phases 38/40: **(i) a new deviation step list**
— the stage-A dip at the single-block prefix
[19] fires no existing hPX2B row (rows covered
b ≤ 6 as whole chunks); zipper tracing shows the
dip is a uniform family for b ≥ 5 with the same
landing shape and cost b + 32 as PX2A0 at [b; 0],
mechanised as `PX2Bgen` in Dev.v (12-step chunk +
sweepF + 23-step tail, b = b′′ + 5, cost b′′ + 37)
and the constructor `hPX2Bgen` in Grind.v;
**(ii) a new boundary lemma** `DIPDESC_even` —
the g0 = 2t + 4 analogue of DIPDESC (PUSH/TDN/TUP
+ LOOPN t grinding the pushed pair to (2, 2),
closing by DIPDESC over that pair; no floor, no
induction). **What is FENCED, with machine
evidence**: beyond stage C's landing
HC [5] 13 1 2, the continuation grind is **not
stack-local** — it consumes the *entire*
remaining passenger stack (the (1, 2)^40 spine,
the residue pair (149, 2), the (1, 2)^334 spine,
the pair (2m − 1230, 2) and all of Pe), cascading
through frames [24; 5], [25; 24; 5] and then
four- and five-block frames whose values are
iterated arithmetic in the stack contents (at the
hsim41 deep-passenger analogue: [26; 25; 24; 5],
then [13; 26; 25; 24; 5]; at a shallower
passenger: [23; 25; 24; 5], then
[7; 23; 25; 24; 5]), and the word walk ends
**stuck** at a B-section over the *empty* stack
(HB [13; 26; 25; 24; 5] 30 1 13 [] 1 at the
analogue), where no hstep rule applies; the raw
machine's next recognised sections there are not
an era REGEN landing. So no continuation lemma
over an arbitrary carried rest exists for
phase 8: closing ESC here needs the
totality/landing theorem for the
deviation-inclusive grind over arbitrary prefixes
(Phase 38's verdict), now with the obstruction
located exactly — the cascade is the grind's
descent through the whole pushdown stack, and a
finite merged unwind cannot follow it because
the frame itself grows without a closed form.
The ESC era law therefore stays at **R ≤ 1276**;
Loop.v is unchanged and H_LOOP's ESC instances
at R ≥ 1278 remain open, now fenced at the
stage-D source HC [5] 13 1 2 over the carried
stack (1, 2) :: (1, 1) :: R2 of PHASE8_TO_STAGE_D.
All forms pre-verified in `rocq/hsim41.py` (ALL
PHASE 41 CHECKS PASS): the PX2Bgen machine form
at 18 cases (first landing at cost b + 32, no
intermediate section), the stage A/B/C word
boundaries at two shrunk analogues, DIPDESC_even
at t ∈ {1, 2, 3, 5}, and the cascade fence
evidence above. No new findings (no F-5). Clean
rebuild: all twenty-four files compile; every
Print Assumptions audit “Closed under the global
context”.

**Phase 42 (2026-11-25): the totality/landing theorem attacked —
and Phase 41's fence corrected.** The Phase 41 conclusion was
that the phase-8 continuation past stage C is a full-stack
cascade with no landing lemma: the word walk "ends stuck at a
B-section over the empty stack" whose "next recognised sections
are not an era REGEN landing". **That reading is wrong, and
Phase 42 corrects it.** The cascade's terminal configuration
*is* the era-landing shape `HB pb a 1 (2β + 1) [] 1` — the
target of every `ESC_TO_REGEN_*` lemma since Phase 29 and the
source of `Grind2.ERA_TAIL`, which converts it to the entry
landing at machine level via `REGEN_gen`, for **arbitrary**
prefix pb (`REGEN_gen`: `run (4s + 22) (gbsec P a 1 s [] 1)
= Some (gcsecR P a (s − 1) [false])`, 2 ≤ s). Phase 41's own
machine trace from the terminal config (hsim41 Part 5) shows
exactly that landing — `HC pb 30 1 2 [] 12` at cost
74 = 4·13 + 22 — followed by TDN (80) and the era-tail
C-section (94): the modelled era REGEN landing, verbatim. The
word model has no `hstep` at the terminal only because
`hREGEN` is stated at pb = [] and `hSTGA` needs G ≥ 3; the era
assembly never needed a word step there (hsim36's dev20 check
already treated the pb-general REGEN shape as a grind landing).
What Phase 41 *did* prove stands: no continuation lemma over
an **arbitrary carried rest** exists — the cascade reads the
whole stack. But over the **era-shaped stack family** the
landing is a precise, testable statement:

> **CASCADE_LANDING**: for every M ≥ 616 and β ≥ 2, the
> stage-D source of `PHASE8_TO_STAGE_D` (Grind9.v) reaches
> `HB pb a 1 (2β + 1) [] 1` for some pb, a with β ≤ a.

**Machine evidence (new file `rocq/hsim42.py`, ALL CHECKS
PASS).** The cascade from the stage-D source was walked on the
shrunk family S(n1, r1, n2, r2, b) = (1, 2) :: (1, 1) ::
(1, 2) :: (1, 2) :: (1, 2)^n1 ++ (r1, 2) :: (1, 1) :: (1, 2) ::
(1, 2) :: (1, 2)^n2 ++ (r2, 2) :: (1, 1) :: (1, 2)^(b − 1)
(the hsim41 analogue is S(7, 22, 3, 26, 6)). At ~50 parameter
points — one-at-a-time sweeps of every parameter (b ∈ 2..12,
n1 ∈ {0, 1, 2, 4, 10}, r1 ∈ {5, 6, 7, 10, 14, 15, 23, 30, 31},
both parities — the real r1 = 149 is odd — n2 ∈ {0, 1, 6, 10},
even r2 ∈ {2, 6, 14, 26}), mixed points, and edge cases
(n2 = 0: 1,056,284 rules, five frame growths; n2 = 1; r2 = 2,
the M = 616 residue; the minimal corner S(0, 6, 3, 2, 2),
46 rules) — **every completed walk terminates at
`HB pb a 1 (2b + 1) [] 1` with b ≤ a**, using only proved
`hstep` constructors (per-point histogram audit; the two
unmechanised hsim rows, PX2A0 at b = 3, 4, never fire in any
cascade walk). Terminal frame values are affine in the
parameters (at the base family: grown blocks n1 + 17,
2n1 + 11, r1 + n2 + 1; a = r2 + 4 for even r2 ≥ 4) — the
landing *shape* is the invariant, the values are not.
Machine-level REGEN from the terminal config is confirmed at
cost 4s + 22 at three parameter points (the REGEN_gen
landing `HC pb a 1 2 [] (s − 1)`). **Growth probes toward the
real parameters** (n1 = 40; r1 = 149; n2 = 334; r2 = 100; two
mixed points) all hit the 3M-rule cap still walking — CAP,
never stuck, never a wrong landing: the word-walk length
grows exponentially in the segment grind parameters (nested
`hGRIND` recursion multiplies segment lengths), so primitive
walking cannot reach the real parameters and the proof must
go through the lemmas, as in every previous phase. **One
genuine fence the tests found**: for **odd r2** (out of
family — the era residue 2M − 1230 is always even) the walk
still lands B-over-empty with G = 1, but at shuttle
**s = 2b + r2**, not 2b + 1 (verified at r2 ∈ {3, 5, 9, 15,
29}; the difference r2 − 1 is independent of b; r2 = 1 is
degenerate, landing at s = 2b + 14 at b = 6, no law asserted).
So β′ = 2β + 4 is an even-residue phenomenon, and
CASCADE_LANDING's parity is load-bearing — the same parity
sensitivity the era laws showed at Phases 35/39.

**Mechanised (new file `rocq/Grind10.v`, 222 lines; Loop.v
953 lines).** (i) **`CASCADE_STAGE4`** — the cascade's rounds
stage, proved in general: for m + 1 ≤ a,
`hsteps (HC pb a 1 2 ((2m + 4, 2) :: P) 1)
(HB pb a 1 (2m + 6) ((2, 2) :: P) 1)` — TDN + TUP +
`hGRIND 0` + `GG_rounds` (Grind2.v). (ii) **`CASCADE_POPFIN`**
— the cascade's final POP chain, proved: for 1 ≤ b,
`hsteps (HB pb a 1 3 (repeat (1, 2) (b − 1)) 1)
(HB pb (a + b − 1) 1 (2b + 1) [] 1)` (Grind6's
`pop_chain_h_app` at s = 3). Every completed hsim42 walk ends
with exactly these two stages: a frame-growth step onto the
rounds stage's source, then the POP chain. (iii) The
**reduction**: `ESC_TO_REGEN_BIG8_of` and `ESC_ERA_LAW_42`
(Grind10.v) prove the phase-8 era law — β ↦ 2β + 4 at
`esc_src (2M + 52) (β − 2)` — from CASCADE_LANDING, by
composing `PHASE7_TO_MID` (stated for all m ≥ 279, so it
covers M ≥ 616 directly), `PHASE8_TO_STAGE_D` and
`ESC_ERA_LAW_of` (Grind3.v); and Loop.v's **`ESC_ITER_BIG8`**
/ `ESC_ITER_BIG8_step` (Part 4c) discharge H_LOOP's ESC
instances at **every even R ≥ 1278** modulo CASCADE_LANDING
(a lemma parameter, like ERA_GEN was — never an axiom).
With `ESC_ITER_1276`, every even R is now covered:
unconditionally for R ≤ 1276, modulo the single named
statement above it. **The remaining core is exactly
CASCADE_LANDING**: its stages 1–3 (the segment grinds at
frames [5], [24; 5], [25; 24; 5]) have parameter-dependent
parses — the frame-growth count across the sweep is 2..6,
not a fixed four stages, and the binding constraint is a
floor *inside* the segment grinds (at the base analogue the
stage-2 boundary grind ends at frame counter exactly
a = r + 2: the floor binds with equality). A proof needs a
totality theorem for the segment grind itself: at each
segment, the grind of a (1, 2)-spine + residue pair at
g0 = 1 over an arbitrary deeper tail, with existential
frame/shuttle values — the grind analogue of `DIPDESC` for
the g0 = 1 regime. That is the precisely-fenced core; the
landing, its last two stages, and the whole reduction to the
era law and the loop are proved. **No F-5**: the correction
concerns the reading of Phase 41's own (correct) machine
evidence, not the proof documents. Full clean rebuild of all
**twenty-five** files passes; a consolidated audit of 25
headline lemmas across all phases (including
`CASCADE_STAGE4`, `CASCADE_POPFIN`, `ESC_ERA_LAW_42`,
`ESC_ITER_BIG8`, `NONHALT_FROM_R_std`) reports "Closed under
the global context" for every one; no admits, no axioms.

**Phase 43 (2026-11-25): CASCADE_LANDING's stages 1–3 proved in
the era regime; the cascade reduced to its stage-4 core.**
Phase 42 left exactly the cascade's stages 1–3 open, with
parameter-dependent parses. Phase 43 parses them on the shrunk
family S(n1, r1, n2, r2, b) of hsim42 **in the era regime —
r1 = 149 is odd**, where the parse differs from hsim42's
even-r1 base analogue — and mechanises them exactly. All
boundary formulas were asserted verbatim in the new file
`rocq/hsim43.py` (ALL PHASE 43 CHECKS PASS) before
mechanisation. Write x = n1 + 17, A1 = 2*n1 + 10,
m1 = (r1 − 7)/2, A_pre = A1 + n2 + 3, s_pre = 2*m1 + 2*n2 + 12
(= r1 + 2*n2 + 5).

**Stage 1** is parity-free: TDN + POP (1, 2) + POP (1, 1) + a
POP chain over the first spine + TUP + `hGRIND_even (n1 + 3)`
+ `hTUP2_1`, landing at `HC [x; 5] A1 1 2 ((r1 − 4, 2) ::
(1, 1) :: Tail)`. **Stages 2+3 merge** in the era regime: the
odd pair (r1 − 4, 2) = (2*m1 + 3, 2) is ground by the new
**`GG_odd`** — `grind_prefix` + the odd GG rounds
**`GG_rounds_odd`** (induction on m1 over
`Grind2.grind_round`) — to a (1, 2) head, so the grind runs
through (1, 1) and the whole second spine before TUP on
(r2, 2); then `hGRIND_even (m1 + n2 + 4)` and `hTUP2_1` land
at the stage-4 source `HC [A_pre + 1; x; 5] s_pre 1 2
((r2 − 4, 2) :: (1, 1) :: Tail)`. This `GG_odd` is the
g0 = 1 totality the Phase 42 fence asked for, in the form the
cascade actually needs: the odd-pair grind at g0 = 1 over an
arbitrary deeper tail, with the explicit floor **m1 + 1 ≤ A1**
— and the merged stage's second floor (hGRIND_even's
m1 + n2 + 4 ≤ A1 + n2 + 3) is the *same* floor. Both are
**M-independent**: r2 enters stages 1–3 only through TUP /
hTUP2_1 / two dispatch branches (era values: 72 ≤ 90,
71 ≤ 89). The branches: **r2 = 4** (M = 617) — the
hGRIND_even target's second pair is (2, 2), hTUP2_1 cannot
fire, `hTRANS2_2` fires instead (terminal A = β + 2 after
POPFIN); **r2 = 2** (M = 616) — after the POPs the head is
the residue (2, 2) itself and `hTRANS2_1` fires directly
(terminal A = s_pre + β + 1). **Stage 4** then splits at the
`CASCADE_STAGE4` floor m4 + 1 ≤ s_pre (m4 = M − 619):
**619 ≤ M ≤ 1440** is the clean regime (CASCADE_STAGE4 +
hTRANS2_1 + CASCADE_POPFIN, all Phase 42); **M = 618**
(r2 = 6) is a fifth branch the composition exposed — the
stage-4 pair is (2, 2) itself and the stage degenerates to
TDN + hTRANS2_1 + POPFIN (machine-checked at the era frame
in hsim43). What remains is the **boundary regime
M ≥ 1441**, where the grind rounds exhaust the counter
budget (j = a) and the walk re-routes through dips / PX2A
re-basings onto a larger budget — the same mechanism as the
even-family point S(7, 22, 0, 26, 6) of hsim42; hsim43 walks
two shrunk odd-family boundary points (S(7, 7, 0, 32, 6):
45,143 rules; S(4, 9, 1, 40, 3): 527,131 rules, 3 frame
growths) onto the era landing shape. It is stated as the
strictly smaller residual core:

> **CASCADE_STAGE4_BIG**: for every M ≥ 1441 and β ≥ 2, the
> stage-4 source `HC [428; 57; 5] 822 1 2 ((2*M − 1234, 2) ::
> (1, 1) :: repeat (1, 2) (β − 1)) 1` reaches
> `HB pb a 1 (2β + 1) [] 1` for some pb, a with β ≤ a.

**Mechanised (new file `rocq/Grind11.v`, 604 lines; Loop.v
1009 lines).** `pop12` (POP chains over (1, 2)-spines),
`GG_rounds_odd`, `GG_odd`, `CASCADE_STAGE1`,
`CASCADE_STAGE23`, `CASCADE_STAGE23_r2_4`,
`CASCADE_STAGE23_r2_2`, the Definition
`CASCADE_STAGE4_BIG`, **`CASCADE_LANDING_of`** (the five-way
composition: CASCADE_LANDING modulo CASCADE_STAGE4_BIG) and
**`ESC_ERA_LAW_43`**; Loop.v Part 4d adds
**`ESC_ITER_BIG8_43` / `ESC_ITER_BIG8_43_step`**, discharging
H_LOOP's ESC instances at every even R ≥ 1278 modulo
CASCADE_STAGE4_BIG. **H_LOOP's ESC side is NOT closed**: it
now rests on CASCADE_STAGE4_BIG alone — one pair at one
fixed frame — in place of the whole three-stage cascade.
No F-6: the M = 618 branch is a case the Phase 42/43
statements did not distinguish, found by the composition
itself (the floor identity 2*M − 1234 = 2*(M − 619) + 4
fails exactly there, by truncated subtraction), not an error
in any proved statement. Full clean rebuild of all
**twenty-six** files passes; a consolidated audit of 28
headline lemmas across all phases (including `GG_odd`,
`CASCADE_STAGE1`, `CASCADE_STAGE23`, `CASCADE_LANDING_of`,
`ESC_ERA_LAW_43`, `ESC_ITER_BIG8_43`,
`NONHALT_FROM_R_std`) reports "Closed under the global
context" for every one; no admits, no axioms.

**Phase 44 (2026-11-25): the stage-4 boundary grind
characterised at the general 3-block frame and mechanised
segment by segment; CASCADE_STAGE4_BIG reduced to the
tail core CASCADE_STAGE4_TAIL.** Phase 43 left the single
core CASCADE_STAGE4_BIG: the grind of the pair
(2*M − 1234, 2) at the fixed frame [428; 57; 5], counter
822, M ≥ 1441. Phase 44 first characterises that grind at
the general frame [f; p; 5] (counter a, pair (2m + 4, 2),
tail (1, 1) :: (1, 2)^(β − 1), boundary regime a ≤ m) in
the new harness `rocq/hsim44.py` (ALL PHASE 44 CHECKS
PASS): the segment boundary configurations below were
asserted verbatim in the walk histories at nine stage-4
points (the S-family regime, era-ratio points with p ≪ f,
a deficit sweep, and the two T3-boundary points
(44, 4, 6, 8, 3) and (50, 5, 6, 8, 3)), at five T4-source
points, and in one growth probe; every walk uses only
proved hstep constructors and lands on the era shape.

The grind's engine is the phase's one new totality,
**`GG_boundary`** — the dip-aware rounds: CASCADE_STAGE4's
clean decomposition (TDN, TUP, `hGRIND` 0, rounds) with
the rounds split at the budget. After a − 1 clean rounds
(the new **`GG_rounds_part`**, GG_rounds with the endpoint
left symbolic) the shuttle is 2a + 4 and the residue pair
is (2(m − a) + 4, 2); the last round's section grind
cannot return to HB — the counter is exhausted — and
re-routes through **TUP + `DIPDESC` a**, emptying the
section onto the PX2A-ready form
`HC pb 0 3 2 (repeat (1, 2) a ++ ((2(m − a) + 2, 2) :: w))`.
The measure is the round count against the counter: the
boundary round is DIPDESC at t = a exactly. On top of it
the segments are: **SEG1** = GG_boundary at [f; p; 5] +
`hPX2A` (re-basing to [5], counter p − 1, g0 = f − 2);
**SEG2** = `hPUSH` + GG_boundary at [5] (counter p − 2,
pair (2·mp + 4, 2) with mp = (f − 8)/2) + `hPX2B5`
(re-basing to [0]); **T1** = POP (1, 1) + `pop12` p +
`hTUP` + `hGRIND_even` p (the (g2, 2) pair re-based to
(g2 − 2, 2) under a fresh (2, 2), g2 = 2(mp − p + 2) + 2);
**T2** = one `hTUP2_1` step onto [p + 5; 0], the pair
becoming (2·m3 + 4, 2) with m3 = mp − p − 1; **T3** = the
era regime m3 ≥ 2p + 4 (equivalently f > 6p + 14 at the
era ratios): GG_boundary at counter 2p + 4 + `hPX2A0`
(the clean regime m3 + 1 ≤ 2p + 4 is `GG_clean`, Phase
29); **T4** at p = 2q + 1 (era q = 28) = `hTUP` +
`grind_prefix` + two rounds + `hTUP` + `DIPDESC` 3 +
`hPX2B0` — the last re-basing, onto the bottom frame []
with shuttle 5.

What remains is the strictly smaller residual core:

> **CASCADE_STAGE4_TAIL**: for every q ≥ 5, β ≥ 2 and
> every v3, vM, a, the tail source
> `HB [] 0 1 5 (TAILs q v3 vM a β) 1` — the stack
> (1, 2)^4 :: (2q − 8, 2) :: (1, 1) :: (1, 2) :: (1, 2) ::
> (1, 2)^(4q + 6) :: (2·v3 + 2, 2) :: (1, 1) :: (1, 2) ::
> (1, 2) :: (1, 2)^a :: (2·vM + 2, 2) :: (1, 1) ::
> (1, 2)^(β − 1) — reaches `HB pb A 1 (2β + 1) [] 1` for
> some pb, A with β ≤ A.

It is strictly smaller than CASCADE_STAGE4_BIG on every
axis: the frame is the bottom frame [] (both PX2A
re-basings and the PX2B0 dip are discharged), the
parameters are the tail's own (q, v3, vM, a, β) with the
era parities baked in (residues 2·v + 2 — the parity
fence of hsim42 forbids the odd forms), and its source is
the T4 landing, not a mid-cascade configuration.
hsim44 Part 4 traverses the tail end-to-end at the
minimal points (97–176 rules); at larger parameters its
grind depths compound (Part 5 probe: S4 boundary reached,
tail still walking at the 6,000,000-rule cap — never
stuck, never a wrong landing), and its sub-structure
re-enters boundary grinds at regrown frames ([5],
[14; 5] in the probe walks): the tail is a grind system
of the same kind, one level down — the next target.

**Mechanised (new file `rocq/Grind12.v`, 537 lines; Loop.v
1069 lines).** `GG_rounds_part`, `GG_boundary`,
`STAGE4_SEG1`, `STAGE4_SEG2`, `STAGE4_T1`, `STAGE4_T2`,
`STAGE4_T3`, `STAGE4_T4`, the Definition
`CASCADE_STAGE4_TAIL`, **`CASCADE_STAGE4_BIG_of`**
(CASCADE_STAGE4_BIG modulo CASCADE_STAGE4_TAIL, at the
era point f = 428, p = 57, a = 822, mp = 210, m3 = 152,
q = 28) and **`ESC_ERA_LAW_44`**; Loop.v Part 4e adds
**`ESC_ITER_BIG8_44` / `ESC_ITER_BIG8_44_step`**,
discharging H_LOOP's ESC instances at every even
R ≥ 1278 modulo CASCADE_STAGE4_TAIL. **H_LOOP's ESC side
is NOT closed**: it now rests on CASCADE_STAGE4_TAIL
alone — the tail at the bottom frame — in place of one
pair at one fixed frame. No F-7: every Phase 44 segment
statement was machine-tested in hsim44.py before
mechanisation; the one identity that failed during the
proof work (the T2 pair identity at p = 1, a
truncated-subtraction corner, refused by lia) was
corrected to its exact domain (p ≥ 2) — a domain
correction to a new lemma, not an error in any proved
statement. Full clean rebuild of all
**twenty-seven** files passes; a consolidated audit of 28
headline lemmas across all phases (including
`GG_boundary`, `STAGE4_SEG1`, `STAGE4_T4`,
`CASCADE_STAGE4_BIG_of`, `ESC_ERA_LAW_44`,
`ESC_ITER_BIG8_44`, `NONHALT_FROM_R`) reports "Closed
under the global context" for every one; no admits, no
axioms.

**Phase 45 (2026-11-25): the stage-4 tail mechanised at
the era slice; CASCADE_STAGE4_BIG reduced to the single
residue core TAIL2_BIG.** Phase 44 left the core
CASCADE_STAGE4_TAIL: the tail traversal at the bottom
frame, over all q ≥ 5, v3, vM, a, β. Its only use in the
whole development is `CASCADE_STAGE4_BIG_of`, which
instantiates it at the **era slice** (q, v3, a) =
(28, 34, 822) (via `S4s_era`). Phase 45 characterises
the tail at that slice in the new harness
`rocq/hsim45.py` (**ALL PHASE 45 CHECKS PASS**: primitive
walks from the tail source at four small points; macro
walks — proved lemmas as macros over a primitive
fallback — at seven era points × β ∈ {2, 3} in the
clean range, with every layer boundary asserted
verbatim; boundary-regime probes at vM = 1653 / 2000 /
5366; a primitive-step audit) and finds a three-layer
parse:

- **Layer 0** (q = 28): `pop12` 4, TUP, PUSH,
  `GG_boundary` (3, 3), PUSHX, `pop12` 3, TUP2_1,
  `GG_boundary` (13, 20), PX2Bgen, pops, TUP,
  `hGRIND_even` 15, TUP2_1, `GG_clean` 4, TRANS2_1 —
  landing at `HB [35; 20; 0] 15 1 3 (TAIL1s v3 vM a b)`.
  Only the (48, 2) residue and its (1, 1) separator are
  touched; (v3, vM, a, β) are carried symbolically.
- **Layer 1** (v3 = 34): `pop12` 120, TUP,
  `hGRIND_even` 119, TUP2_1, `GG_clean` 31, TRANS2_1 —
  landing at `HB [243; 135; 35; 20; 0] 69 1 3
  (TAIL2s vM β)`.
- **Layer 2** (a = 822): `pop12` 824 reaches the
  residue state `HB [243; 135; 35; 20; 0] 893 1 1651
  ((2·vM + 2, 2) :: (1, 1) :: (1, 2)^(β − 1))`. For
  **vM ≤ 1652** the residue closes cleanly: TUP,
  `hGRIND_even` 823, then TRANS2_1 (vM = 0), TRANS2_2
  (vM = 1), TDN + TRANS2_1 (vM = 2) or TUP2_1 +
  `GG_clean` (vM − 3) + TRANS2_1 (3 ≤ vM ≤ 1652), then
  the POP chain; final counters β + 1651 / β + 2 /
  β + 4 / 2·vM + β, all ≥ β (asserted verbatim in
  hsim45 Part 2). For **vM ≥ 1653** the pair
  (2·vM − 2, 2) at counter 1650 is in the boundary
  regime: `GG_boundary` (1650, vM − 3) lands at
  `HC [893; 243; 135; 35; 20; 0] 0 3 2` (spine 1650 ++
  ((2·vM − 3304, 2) :: (1, 1) :: spine (β − 1))) and
  PX2A pops to [135; 35; 20; 0] with g0 = 891 — a
  frame-dependent dip descent. The macro walk
  *completes* there (vM = 1653 / 2000 / 5366, finals
  asserted verbatim in hsim45 Part 3), but its length
  grows with vM (4473 / 5165 / 14529 macro steps) and
  the descent's sub-parses depend on the frame blocks:
  no uniform cycle exists in the current lemma
  vocabulary — the Phase 38 wall, one level down.

What remains is the strictly smaller residual core:

> **TAIL2_BIG**: for every vM ≥ 1653 and β ≥ 2, the
> residue state `HB [243; 135; 35; 20; 0] 893 1 1651
> ((2 * vM + 2, 2) :: (1, 1) :: repeat (1, 2) (β − 1)) 1`
> reaches `HB pb A 1 (2 * β + 1) [] 1` for some pb, A
> with β ≤ A.

It is smaller than CASCADE_STAGE4_TAIL on every axis:
one pair at one fixed state (frame, counter and
shuttle all fixed), one parameter (vM, with β carried
only in the final POP spine), and only the boundary
range vM ≥ 1653 — the parameters q, v3, a are
discharged, and the clean range is proved. Stated
plainly: **Grind12's universal CASCADE_STAGE4_TAIL
does NOT fall in Phase 45** — it is strictly stronger
than the proof needs — **but H_LOOP's ESC side now
rests on TAIL2_BIG alone**: via `TAIL_ERA_of`,
**`CASCADE_STAGE4_BIG_45`** (Grind12's SEG1–T4
composition with the era tail supplied by the slice)
and **`ESC_ERA_LAW_45`**, and Loop.v Part 4f's
**`ESC_ITER_BIG8_45` / `ESC_ITER_BIG8_45_step`**, the
ESC instances at every even R ≥ 1278 discharge modulo
TAIL2_BIG. No F-8: every Phase 45 segment statement
was machine-tested in hsim45.py before mechanisation,
and Grind13.v compiled on its first full build.

**Phase 46 (2026-11-25): the TAIL2_BIG descent
mechanised; TAIL2_BIG proved for vM ≤ 5365 and reduced
to the END-state core TAIL2_END.** Phase 45 left the
core TAIL2_BIG, blocked — per its report — by the
frame-dependent dip descent after `GG_boundary`
(1650, vM − 3) and PX2A at frame [135; 35; 20; 0],
g0 = 891, with no uniform cycle in the vocabulary.
Phase 46 traces that descent in the new harness
`rocq/hsim46.py` (**ALL PHASE 46 CHECKS PASS**: all
51 waypoints of the descent asserted verbatim, in
order, at k = vM − 1652 ∈ {1, 2, 3, 48, 348, 3713} ×
β ∈ {2, 3}; the END parses and finals asserted for
k ∈ {1, 2, 3, 4, 5, 10, 100, 3712, 3713}; full
TAIL2_BIG source walks at vM ∈ {1653, 1654, 1655,
2000, 5365} × β ∈ {2, 3}; the k ≥ 3714 fence finals
asserted verbatim; a primitive-step audit) and finds
the descent is a **fixed parse, uniform in (k, β)** —
the Phase 45 "frame-dependent sub-parses" are the
four dip levels of one recursion, each closed by one
new lemma:

- **DIPGRIND** (the boundary rounds at a general
  counter): `HC pb A 3 2 ((2A + r, 2) :: w) G` →
  `HC pb 0 3 2 (spine A ++ ((r, 2) :: w)) G` for
  1 ≤ A, 1 ≤ r — proof `hGRIND` 0 +
  `GG_rounds_part` (A − 1) + TUP + `DIPDESC` A. The
  four levels are (A, r) = (241, 405) at
  [135; 35; 20; 0], (33, 63) at [20; 0], (3, 6) at
  [0], (3, 2) at [] over the pair (4, 2).
- Between levels: PX2A, PX2A0, PX2B0 + `pop12` 4,
  PUSHX + `pop12` 3; frame regrowth TUP2_1 + TDN +
  TRANS2_1 onto [14; 5], `pop12` 35; the (63, 2)
  pair by TUP + `hGRIND_even` 34 + TUP2_1 + TDN +
  TUP onto [40; 14; 5]; the (405, 2) pair likewise
  (`hGRIND_even` 273) onto [317; 40; 14; 5].
- **CLEANG_odd** (the clean grind of an odd pair
  (2m + 3, 2) at counter 3, floor m + 2 ≤ a2): the
  (57, 2) and (399, 2) pairs grind cleanly to (1, 2);
  `pop12` 1, POP, `pop12` 243 / 1652 close the
  descent at the **END state**
  `HB [317; 40; 14; 5] 2204 1 3711
  ((2k, 2) :: (1, 1) :: (1, 2)^(β − 1))`. The whole
  descent is one hsteps chain, **`DESCENT46`**, with
  no side conditions on k (the front is
  `TAIL2_FRONT`).

The END state then closes **uniformly for
1 ≤ k ≤ 3713** (`END46_1`, k = 1: TRANS2_1 +
CASCADE_POPFIN, A = 3711 + β; `END46_2`, k = 2:
TRANS2_2, A = β + 2; `END46_3`, k = 3: A = β + 4;
`END46_big`, 4 ≤ k ≤ 3713: A = 2k + β − 2): after
TUP + `hGRIND_even` 1853 + TUP2_1 + TDN + TUP, the
pair (2k − 6, 2) grinds cleanly at counter 3710 by
the new **CLEANG_even** (the clean grind of an even
pair (2m + 2, 2) at counter 3, floor m + 1 ≤ a2),
then TRANS2_1 + CASCADE_POPFIN. CLEANG_even's floor
is exactly 2k − 6 ≤ 2·3710 ⟺ k ≤ 3713. At
**k ≥ 3714** the rounds take the DIPDESC boundary
instead (hsim46 Part 4: the boundary config
`HC [2204; 317; 40; 14; 5] 3710 7423
((2, 2) :: (1, 1) :: ...)` occurs at k = 3714) and
the walk completes only through a further descent
whose finals gain a cycle per k-band (k = 3714 →
frame [4002; 1279; 745; 151; 77; 35; 20; 0],
A = 7429; k = 5000 → frame
[7427; 4001; 1279; 745; 151; 77; 35; 20; 0]) — the
Phase 38 wall, one level further down; no finite
case analysis in the current vocabulary closes
every k.

What remains is the strictly smaller residual core:

> **TAIL2_END**: for every k ≥ 3714 and β ≥ 2, the
> END state `HB [317; 40; 14; 5] 2204 1 3711
> ((2 * k, 2) :: (1, 1) :: repeat (1, 2) (β − 1)) 1`
> reaches `HB pb A 1 (2 * β + 1) [] 1` for some pb, A
> with β ≤ A.

It is smaller than TAIL2_BIG on every axis: one
B-section state (no 1651-counter front, no
four-level descent), one pair, and only the range
k ≥ 3714 (vM ≥ 5366) — the range vM ≤ 5365 is
proved. Stated plainly: **TAIL2_BIG does NOT fall
outright in Phase 46 — it is PROVED for
1653 ≤ vM ≤ 5365 and reduced, above that, to
TAIL2_END**: via **`TAIL2_BIG_of`** and
**`ESC_ERA_LAW_46`**, and Loop.v Part 4g's
**`ESC_ITER_BIG8_46` / `ESC_ITER_BIG8_46_step`**,
**H_LOOP's ESC side now rests on TAIL2_END alone**.
No F-9: every Phase 46 segment statement was
machine-tested in hsim46.py before mechanisation
(the two checker corrections during development —
bundle-intermediate configs missing from the walk
sequence, and the descent walk continuing past END
to the era landing — were harness display issues,
not statement errors; the mechanised statements are
exactly the asserted ones).

**Mechanised (new file `rocq/Grind14.v`, 730 lines;
Loop.v 1207 lines).** Arithmetic-form step wrappers
`sTUP`, `sPUSH`, `sTDN`, `sPOP1`, `sTUP2_1`,
`sTRANS2_1`; `DIPGRIND`, `CLEANG_odd`,
`CLEANG_even`; the descent stacks `PXs`, `W1s`,
`W2s`; `TAIL2_FRONT`, `DESCENT46`; `END46_1`,
`END46_2`, `END46_3`, `END46_big`; the Definition
`TAIL2_END`; `TAIL2_BIG_of`, `ESC_ERA_LAW_46`;
Loop.v Part 4g adds `ESC_ITER_BIG8_46` /
`ESC_ITER_BIG8_46_step`. Full clean rebuild of all
**twenty-nine** files passes (~3.5 min); Grind14.v's
own 11 audits and Loop.v's 33 audits are closed,
and a consolidated audit of 21 headline lemmas
(`DIPGRIND`, `CLEANG_odd`, `CLEANG_even`,
`TAIL2_FRONT`, `DESCENT46`, `END46_1`, `END46_2`,
`END46_3`, `END46_big`, `TAIL2_BIG_of`,
`ESC_ERA_LAW_46`, `ESC_ITER_BIG8_46`,
`ESC_ITER_BIG8_46_step`, `TAIL2_CLEAN`,
`CASCADE_STAGE4_BIG_45`, `ESC_ERA_LAW_45`,
`ESC_ITER_BIG8_45`, `GG_boundary`,
`CASCADE_STAGE4_BIG_of`, `NONHALT_FROM_R`,
`NONHALT_FROM_R_std`) reports "Closed under the
global context" for every one; no Admitted / Axiom
/ Parameter in the 16,607 lines of .v sources. The
checkpointed phase10 background run was not
disturbed (read-only checks only; its
checkpoint/log timestamps remain 2026-11-24).

**Mechanised (new file `rocq/Grind13.v`, 565 lines;
Loop.v 1135 lines).** `TAIL_LAYER0`, `TAIL_LAYER1`,
the Definition `TAIL2_BIG`, `TAIL2_CLEAN`,
`TAIL2_ALL`, `TAIL_ERA_of`, `CASCADE_STAGE4_BIG_45`,
`ESC_ERA_LAW_45`; Loop.v Part 4f adds
`ESC_ITER_BIG8_45` / `ESC_ITER_BIG8_45_step`. Full
clean rebuild of all **twenty-eight** files passes
(~3.1 min); Grind13.v's own 7 audits and Loop.v's 31
audits are closed, and a consolidated audit of 15
headline lemmas (`TAIL_LAYER0`, `TAIL_LAYER1`,
`TAIL2_CLEAN`, `TAIL2_ALL`, `TAIL_ERA_of`,
`CASCADE_STAGE4_BIG_45`, `ESC_ERA_LAW_45`,
`ESC_ITER_BIG8_45`, `ESC_ITER_BIG8_45_step`,
`GG_boundary`, `CASCADE_STAGE4_BIG_of`,
`ESC_ERA_LAW_44`, `ESC_ITER_BIG8_44`,
`NONHALT_FROM_R`, `NONHALT_FROM_R_std`) reports
"Closed under the global context" for every one; no
Admitted / Axiom / Parameter in the 17,505 lines of
.v sources. The checkpointed phase10 background run
was not disturbed (read-only checks only; its
checkpoint/log timestamps remain 2026-11-24).

**Phase 47 (2026-11-26): the END state's first
re-descent cycle mechanised as a fixed parse;
TAIL2_END proved for the whole first k-band
3714 ≤ k ≤ 11142 and reduced to the TOP-state core
TAIL2_END2.** Phase 46 left the core TAIL2_END — the
END totality at k ≥ 3714, where `END46_big`'s final
clean grind (`CLEANG_even` at counter 3710) fails
its floor 2k − 6 ≤ 2·3710, the rounds take the
DIPDESC boundary, and the finals gain a cycle per
k-band. Phase 47 traces that re-descent in the new
harness `rocq/hsim47.py` (**ALL PHASE 47 CHECKS
PASS**: the 37-waypoint chain asserted verbatim, in
order, at (k, β) ∈ {(3714, 2), (3714, 3), (3715, 2),
(4000, 2), (5000, 3), (11142, 2), (11143, 2),
(12000, 2)}; the band finals asserted verbatim; the
cycle-2 fence — the GRIND2 state and the second
DIPGRIND landing — asserted at k = 11143 / 12000 /
20000; a primitive-step audit) and finds the
re-descent is **NOT a return to the END state** —
no END-shaped configuration recurs, so there is no
cycle for an induction to close — it is another
**fixed parse, uniform in (k, β)**, in which the
residue pair (ρ, 2), ρ = 2(k − 3713), rides
untouched at the bottom of the stack:

- **END47_FRONT**: TUP + `hGRIND_even` 1853 +
  TUP2_1 + TDN + TUP lands on the DIPGRIND source
  `HC [2204; 317; 40; 14; 5] 3710 3 2
  ((2k − 6, 2) :: tail)`; **DIPGRIND (3710, ρ)**
  (Grind14.v's boundary rounds) then empties the
  (1, 2)-spine over the carried stack
  W = ((ρ, 2) :: (1, 1) :: (1, 2)^(β − 1)).
- **CASCADE47** (a fixed parse of 34 segments;
  every frame and counter a literal; the carried
  stack W is never inspected, so the lemma is
  stated for an **arbitrary tail w**): ten DIPGRIND
  levels at (315, 1568), (12, 10), (636, 290),
  (31, 258), (3, 5), (3, 2), (72, 108), (3, 36),
  (3, 2), (13, 4), landing at
  MID = `HB [1279; 745; 151; 77; 35; 20; 0] 289 1 3
  ((1, 2)^3712 ++ W)`; `pop12` 3712 then gives the
  **TOP state**
  `HB [1279; 745; 151; 77; 35; 20; 0] 4001 1 7427 W`
  (**END47_TO_TOP**, uniform for every k ≥ 3714).
- **TOP closes by the size of ρ**: ρ = 2
  (**TOP47_2**: TRANS2_1 + CASCADE_POPFIN,
  A = 7427 + β); ρ = 4 (**TOP47_4**: TUP +
  `hGRIND_even` 3711 + TRANS2_2 + CASCADE_POPFIN,
  A = β + 2); ρ = 6 (**TOP47_6**: TUP +
  `hGRIND_even` 3711 + TUP2_1 + TDN + TRANS2_1 +
  CASCADE_POPFIN, A = β + 4 — after TUP2_1 the pair
  is (2, 2) itself, so TRANS2_1 fires at once and
  no GRIND2 state occurs); and band 1,
  8 ≤ ρ ≤ 14858 (**TOP47_BAND**, ρ = 2j,
  4 ≤ j ≤ 7429: TUP + `hGRIND_even` 3711 + TUP2_1
  + TDN + TUP onto
  `HC [4001; 1279; …] 7426 3 2 ((ρ − 6, 2) :: tail)`,
  whose pair grinds **cleanly** by CLEANG_even —
  the floor (ρ − 8)/2 + 1 ≤ 7426 is exactly
  ρ ≤ 14858 — then TRANS2_1 + CASCADE_POPFIN,
  A = ρ + β − 2).

For ρ ≥ 14860 (k ≥ 11143) the pair (ρ − 6, 2) at
counter 7426 exceeds the CLEANG_even floor and the
rounds take the DIPDESC boundary a **second** time
(hsim47 Part 3: the GRIND2 state and the
DIPGRIND (7426, ρ − 14858) landing both occur at
k = 11143, 12000, 20000). The second descent is a
**new cascade with different constants** (frames
[745; …], [225; 40; 14; 5], [1589; …] — not the
first cascade repeated), so the bands are finite
parses rather than a cycle induction in the
current vocabulary.

What remains is the strictly smaller residual core:

> **TAIL2_END2**: for every j ≥ 7430 and β ≥ 2, the
> TOP state `HB [1279; 745; 151; 77; 35; 20; 0]
> 4001 1 7427 ((2 * j, 2) :: (1, 1) ::
> repeat (1, 2) (β − 1)) 1` reaches
> `HB pb A 1 (2 * β + 1) [] 1` for some pb, A
> with β ≤ A.

It is smaller than TAIL2_END on every axis: one
pair at one fixed TOP state (one full cycle below
the END state), and only the range k ≥ 11143 —
the whole first band 3714 ≤ k ≤ 11142 is proved.
Stated plainly: **TAIL2_END does NOT fall outright
in Phase 47 — it is PROVED for
3714 ≤ k ≤ 11142 and reduced, above that, to
TAIL2_END2**: via **`TAIL2_END_of47`** and
**`ESC_ERA_LAW_47`**, and Loop.v Part 4h's
**`ESC_ITER_BIG8_47` / `ESC_ITER_BIG8_47_step`**,
**H_LOOP's ESC side now rests on TAIL2_END2
alone**. No F-10: every Phase 47 segment statement
was machine-tested in hsim47.py before
mechanisation.

**Mechanised (new file `rocq/Grind15.v`, 1303
lines; Loop.v 1267 lines).** `END47_FRONT`,
`CASCADE47`, `END47_TO_TOP`, `TOP47_2`, `TOP47_4`,
`TOP47_6`, `TOP47_BAND`, the Definition
`TAIL2_END2`, `TAIL2_END_of47`, `ESC_ERA_LAW_47`;
Loop.v Part 4h adds `ESC_ITER_BIG8_47` /
`ESC_ITER_BIG8_47_step`. Full clean rebuild of all
**thirty** files passes; Grind15.v's own 9 audits
and Loop.v's new `ESC_ITER_BIG8_47` /
`ESC_ITER_BIG8_47_step` audits report "Closed
under the global context"; no Admitted / Axiom /
Parameter in the 17,970 lines of .v sources. The
checkpointed phase10 background run was not
disturbed (read-only checks only; its
checkpoint/log timestamps remain 2026-11-24).

**Phase 48 (2026-11-26): the TOP state's second
descent mechanised as a fixed parse; TAIL2_END2
proved for 7430 ≤ j ≤ 23730 and reduced to the
TOP2-state core TAIL2_END3.** Phase 47 left the
core TAIL2_END2 — the TOP totality at ρ = 2j,
j ≥ 7430, where the GRIND2 pair (ρ − 6, 2) at
counter 7426 exceeds the `CLEANG_even` floor
ρ ≤ 14858 and the rounds take the DIPDESC boundary
a second time. Phase 48 traces that second descent
in the new harness `rocq/hsim48.py` (**ALL PHASE 48
CHECKS PASS**: the walk from TOP(7430, 2) completes
in 19,692 macro steps; the 26-waypoint CASCADE48
chain asserted verbatim, in order, at
(j, β) ∈ {(7430, 2), (7430, 3), (7431, 2),
(8000, 2), (23730, 2), (23731, 2)}, including a
junk-tail probe proving the parse is tail-blind;
the TOP2 band finals asserted verbatim at eight
points; the third fence — the GRIND3 state and the
DIPGRIND (16298, r − 32602) landing — asserted at
j = 23731 / 24000 / 30000; a primitive-step audit)
and finds the second descent is again a **fixed
parse, uniform in (j, β)**:

- **TOP48_TO_TOP2**: TOP's front (TUP +
  `hGRIND_even` 3711 + TUP2_1 + TDN + TUP — the
  first five steps of `TOP47_BAND`) reaches GRIND2,
  and **DIPGRIND (7426, 2(j − 7429))** lands on the
  DIP2 spine `HC [4001; 1279; 745; 151; 77; 35;
  20; 0] 0 3 2 ((1, 2)^7426 ++ W)`,
  W = ((2(j − 7429), 2) :: (1, 1) :: (1, 2)^(β − 1)).
- **CASCADE48** (a fixed parse of 24 segments;
  every frame and counter a literal; stated for an
  **arbitrary tail w**): five DIPGRIND levels at
  (1277, 1441), (149, 441), (33, 5), (3, 6),
  (3, 2), the bottom-frame excursion through
  PX2B0 / PUSHX, and the regrowth by
  TUP2_1 + TDN + TRANS2_1 and the
  `CLEANG_odd` levels at pairs (435, 2) and
  (1435, 2), landing at the **TOP2 state**
  `HB [1589; 225; 40; 14; 5] 10430 1 16299 W`.
- **TOP2 closes by the size of r = 2(j − 7429)**:
  r = 2 (**TOP48_2**: TRANS2_1 + CASCADE_POPFIN,
  A = 16299 + β); r = 4 (**TOP48_4**: TUP +
  `hGRIND_even` 8147 + TRANS2_2 + CASCADE_POPFIN,
  A = β + 2); r = 6 (**TOP48_6**: TUP +
  `hGRIND_even` 8147 + TUP2_1 + TDN + TRANS2_1 +
  CASCADE_POPFIN, A = β + 4); and band 2,
  8 ≤ r ≤ 32602 (**TOP48_BAND**, r = 2j₂,
  4 ≤ j₂ ≤ 16301: TUP + `hGRIND_even` 8147 +
  TUP2_1 + TDN + TUP onto
  `HC [10430; 1589; …] 16298 3 2 ((r − 6, 2) ::
  tail)`, whose pair grinds **cleanly** by
  CLEANG_even — the floor (r − 8)/2 + 1 ≤ 16298 is
  exactly r ≤ 32602 — then TRANS2_1 +
  CASCADE_POPFIN, A = r + β − 2).

One harness-caught correction (no proved statement
affected): the first characterisation draft put
GRIND3's counter at 10430 (band r ≤ 20866); the
harness's final-frame assertions refuted it — as
at GRIND2 in Phase 47, TUP2_1 moves the shuttle
16298 into the counter slot, so the band counter
is **16298** and the band is r ≤ 32602
(j ≤ 23730). hsim48 was corrected and re-run to
ALL PASS before mechanising.

For r ≥ 32604 (j ≥ 23731) the pair (r − 6, 2) at
counter 16298 exceeds the CLEANG_even floor and
the rounds take the DIPDESC boundary a **third**
time (hsim48 Part 3: the GRIND3 state and the
DIPGRIND (16298, r − 32602) landing both occur at
j = 23731, 24000, 30000). The third descent is
again a **new cascade with different constants**,
not the second one repeated, so the bands remain
finite parses rather than a cycle induction in the
current vocabulary.

What remains is the strictly smaller residual core:

> **TAIL2_END3**: for every j ≥ 16302 and β ≥ 2, the
> TOP2 state `HB [1589; 225; 40; 14; 5]
> 10430 1 16299 ((2 * j, 2) :: (1, 1) ::
> repeat (1, 2) (β − 1)) 1` reaches
> `HB pb A 1 (2 * β + 1) [] 1` for some pb, A
> with β ≤ A.

It is smaller than TAIL2_END2 on every axis: one
pair at one fixed TOP2 state (one full cycle below
the TOP state), and only the range j ≥ 23731 —
the whole range 7430 ≤ j ≤ 23730 is proved.
Stated plainly: **TAIL2_END2 does NOT fall outright
in Phase 48 — it is PROVED for
7430 ≤ j ≤ 23730 and reduced, above that, to
TAIL2_END3**: via **`TAIL2_END2_of48`** and
**`ESC_ERA_LAW_48`**, and Loop.v Part 4i's
**`ESC_ITER_BIG8_48` / `ESC_ITER_BIG8_48_step`**,
**H_LOOP's ESC side now rests on TAIL2_END3
alone**. The reduction chain CASCADE_LANDING →
CASCADE_STAGE4_BIG → CASCADE_STAGE4_TAIL →
TAIL2_BIG → TAIL2_END → TAIL2_END2 → TAIL2_END3 is
fully mechanised. No F-11: every Phase 48 segment
statement was machine-tested in hsim48.py before
mechanisation (the one wrong draft constant was
caught by the harness, not by the prover).

**Mechanised (new file `rocq/Grind16.v`, 986
lines; Loop.v 1330 lines).** `CASCADE48`,
`TOP48_TO_TOP2`, `TOP48_2`, `TOP48_4`, `TOP48_6`,
`TOP48_BAND`, the Definition `TAIL2_END3`,
`TAIL2_END2_of48`, `ESC_ERA_LAW_48`; Loop.v
Part 4i adds `ESC_ITER_BIG8_48` /
`ESC_ITER_BIG8_48_step`. Full clean rebuild of all
**thirty-one** files passes (~6 min); Grind16.v's
own 8 audits and Loop.v's 37 audits report "Closed
under the global context" (195 closed audits
across all thirty-one build logs, no Axioms
sections); no Admitted / Axiom / Parameter in the
19,019 lines of .v sources. The checkpointed
phase10 background run was not disturbed
(read-only checks only; its checkpoint/log
timestamps remain 2026-11-24).

**Phase 49 (2026-11-26): the TOP2 state's third
descent mechanised as a fixed parse; TAIL2_END3
proved for 16302 ≤ j ≤ 48906 and reduced to the
TOP3-state core TAIL2_END4.** Phase 48 left the
core TAIL2_END3 — the TOP2 totality at r = 2j,
j ≥ 16302, where the GRIND3 pair (r − 6, 2) at
counter 16298 exceeds the `CLEANG_even` floor
r ≤ 32602 and the rounds take the DIPDESC boundary
a third time. Phase 49 traces that third descent
in the new harness `rocq/hsim49.py` (**ALL PHASE 49
CHECKS PASS**: the 49-waypoint CASCADE49 chain
asserted verbatim, in order, at
(j, β) ∈ {(16302, 2), (16302, 3), (16303, 2),
(20000, 2), (48906, 2)}, including a junk-tail
probe proving the parse is tail-blind; the TOP3
band finals asserted verbatim at eight points;
the fourth fence — the GRIND4 state and the
DIPGRIND (32602, r3 − 65210) landing — asserted at
j = 48907 / 49000 / 60000; a primitive-step audit)
and finds the third descent is again a **fixed
parse, uniform in (j, β)**:

- **TOP49_TO_TOP3**: TOP2's front (TUP +
  `hGRIND_even` 8147 + TUP2_1 + TDN + TUP — the
  `TOP48_BAND` front shape) reaches GRIND3, and
  **DIPGRIND (16298, 2(j − 16301))** lands on the
  DIP3 spine `HC [10430; 1589; 225; 40; 14; 5]
  0 3 2 ((1, 2)^16298 ++ W)`,
  W = ((2(j − 16301), 2) :: (1, 1) :: (1, 2)^(β − 1)).
- **CASCADE49** (a fixed parse of 47 segments;
  every frame and counter a literal; stated for an
  **arbitrary tail w**): fourteen DIPGRIND levels
  at (1587, 7250), (38, 143), (3, 2), (3322, 600),
  (52, 1563), (112, 1333), (3, 45), (13, 13),
  (242, 843), (18, 108), (43, 16), (3, 6), (18, 2),
  (3, 2), eight fronts (TUP + `hGRIND_even` t +
  TUP2_1 + TDN + TUP) at pairs 143, 7250, 1563, 13,
  1333, 16, 843, 600, three PX2Bgen dips, three
  bottom-frame excursions (PX2B0 / PUSHX), and the
  `CLEANG_odd` levels 67, 2, 417 and `CLEANG_even`
  levels 4, 296, landing at the **TOP3 state**
  `HB [7493; 3816; 259; 93; 50; 14; 5] 16899 1
  32603 W`.
- **TOP3 closes by the size of r3 = 2(j − 16301)**:
  r3 = 2 (**TOP49_2**: TRANS2_1 + CASCADE_POPFIN,
  A = 32603 + β); r3 = 4 (**TOP49_4**: TUP +
  `hGRIND_even` 16299 + TRANS2_2 + CASCADE_POPFIN,
  A = β + 2); r3 = 6 (**TOP49_6**: TUP +
  `hGRIND_even` 16299 + TUP2_1 + TDN + TRANS2_1 +
  CASCADE_POPFIN, A = β + 4); and band 3,
  8 ≤ r3 ≤ 65210 (**TOP49_BAND**, r3 = 2j₃,
  4 ≤ j₃ ≤ 32605: TUP + `hGRIND_even` 16299 +
  TUP2_1 + TDN + TUP onto
  `HC [16899; 7493; …] 32602 3 2 ((r3 − 6, 2) ::
  tail)`, whose pair grinds **cleanly** by
  CLEANG_even — the floor (r3 − 8)/2 + 1 ≤ 32602 is
  exactly r3 ≤ 65210 — then TRANS2_1 +
  CASCADE_POPFIN, A = r3 + β − 2).

No harness-caught correction this phase: the
characterisation matched the Phase 46–48 pattern
on the first full run. (One harness-engineering
note: the recording walker was OOM-killed on the
~50k-pair stacks of this descent, so hsim49 walks
with a streaming variant of the same recorder;
the recorded waypoints and finals are unchanged.)

For r3 ≥ 65212 (j₃ ≥ 32606, i.e. TOP2-parameter
j ≥ 48907) the pair (r3 − 6, 2) at counter 32602
exceeds the CLEANG_even floor and the rounds take
the DIPDESC boundary a **fourth** time (hsim49
Part 3: the GRIND4 state and the
DIPGRIND (32602, r3 − 65210) landing both occur at
j = 48907, 49000, 60000). The fourth descent is
expected to be again a **new cascade with
different constants**, not the third one repeated,
so the bands remain finite parses rather than a
cycle induction in the current vocabulary.

What remains is the strictly smaller residual core:

> **TAIL2_END4**: for every j ≥ 32606 and β ≥ 2, the
> TOP3 state `HB [7493; 3816; 259; 93; 50; 14; 5]
> 16899 1 32603 ((2 * j, 2) :: (1, 1) ::
> repeat (1, 2) (β − 1)) 1` reaches
> `HB pb A 1 (2 * β + 1) [] 1` for some pb, A
> with β ≤ A.

It is smaller than TAIL2_END3 on every axis: one
pair at one fixed TOP3 state (one full cycle below
the TOP2 state), and only the range j ≥ 48907 in
TOP2 parameters — the whole range
16302 ≤ j ≤ 48906 is proved. The core's range
shrank from [16302, ∞) to [48907, ∞); the band
width roughly doubled again (16302 → 48906).
Stated plainly: **TAIL2_END3 does NOT fall outright
in Phase 49 — it is PROVED for
16302 ≤ j ≤ 48906 and reduced, above that, to
TAIL2_END4**: via **`TAIL2_END3_of49`** and
**`ESC_ERA_LAW_49`**, and Loop.v Part 4j's
**`ESC_ITER_BIG8_49` / `ESC_ITER_BIG8_49_step`**,
**H_LOOP's ESC side now rests on TAIL2_END4
alone**. The reduction chain CASCADE_LANDING →
CASCADE_STAGE4_BIG → CASCADE_STAGE4_TAIL →
TAIL2_BIG → TAIL2_END → TAIL2_END2 → TAIL2_END3 →
TAIL2_END4 is fully mechanised. No F-12: every
Phase 49 segment statement was machine-tested in
hsim49.py before mechanisation.

**Mechanised (new file `rocq/Grind17.v`, 2068
lines; Loop.v 1396 lines).** `CASCADE49`,
`TOP49_TO_TOP3`, `TOP49_2`, `TOP49_4`, `TOP49_6`,
`TOP49_BAND`, the Definition `TAIL2_END4`,
`TAIL2_END3_of49`, `ESC_ERA_LAW_49`; Loop.v
Part 4j adds `ESC_ITER_BIG8_49` /
`ESC_ITER_BIG8_49_step`. Full clean rebuild of all
**thirty-two** files passes (~7.5 min); Grind17.v's
own 8 audits and Loop.v's 39 audits report "Closed
under the global context" (205 closed audits
across all thirty-two build logs, no Axioms
sections); no Admitted / Axiom / Parameter in the
21,153 lines of .v sources. The checkpointed
phase10 background run was not disturbed
(read-only checks only; its checkpoint/log
timestamps remain 2026-11-24).

**Phase 50 (2026-11-26): the TOP3 state's fourth
descent mechanised as a fixed parse; TAIL2_END4
proved for 32606 ≤ j ≤ 99728 and reduced to the
TOP4-state core TAIL2_END5.** Phase 49 left the
core TAIL2_END4 — the TOP3 totality at r3 = 2j,
j ≥ 32606, where the GRIND4 pair (r3 − 6, 2) at
counter 32602 exceeds the `CLEANG_even` floor
r3 ≤ 65210 and the rounds take the DIPDESC boundary
a fourth time. Phase 50 traces that fourth descent
in the new harness `rocq/hsim50.py` (**ALL PHASE 50
CHECKS PASS**: the 82-waypoint CASCADE50 chain
asserted verbatim, in order, at
(j, β) ∈ {(32606, 2), (32606, 3), (32607, 2),
(40000, 2), (99728, 2)}, including a junk-tail
probe proving the parse is tail-blind; the TOP4
band finals asserted verbatim at nine points;
the fifth fence — the GRIND5 state and the
DIPGRIND (67120, r4 − 134246) landing — asserted at
j = 99729 / 99800 / 120000; a primitive-step audit)
and finds the fourth descent is again a **fixed
parse, uniform in (j, β)**:

- **TOP50_TO_TOP4**: TOP3's front (TUP +
  `hGRIND_even` 16299 + TUP2_1 + TDN + TUP — the
  `TOP49_BAND` front shape) reaches GRIND4, and
  **DIPGRIND (32602, 2(j − 32605))** lands on the
  DIP4 spine `HC [16899; 7493; 3816; 259; 93; 50;
  14; 5] 0 3 2 ((1, 2)^32602 ++ W)`,
  W = ((2(j − 32605), 2) :: (1, 1) :: (1, 2)^(β − 1)).
- **CASCADE50** (a fixed parse of 64 segments;
  every frame and counter a literal; stated for an
  **arbitrary tail w**): eleven DIPGRIND levels
  at (7491, 1911), (257, 3296), (612, 2066),
  (12, 279), (32, 209), (3, 5), (3, 2), (74, 55),
  (3, 37), (3, 2), (13, 5), six full fronts (TUP +
  `hGRIND_even` t + TUP2_1 + TDN + TUP) at pairs
  3296, 279, 209, 55, 2066, 1911 and one partial
  front at pair 5, three PX2A + PUSH + TDN + TUP
  descents, two PX2Bgen dips, one PX2B0 dip, three
  PUSHX bottom excursions, and the `CLEANG_odd`
  levels 23, 951 and `CLEANG_even` level 1029,
  landing at the **TOP4 state**
  `HB [9558; 1285; 774; 112; 20; 0] 47594 1
  67121 W`.
- **TOP4 closes by the size of r4 = 2(j − 32605)**:
  r4 = 2 (**TOP50_2**: TRANS2_1 + CASCADE_POPFIN,
  A = 67121 + β); r4 = 4 (**TOP50_4**: TUP +
  `hGRIND_even` 33558 + TRANS2_2 + CASCADE_POPFIN,
  A = β + 2); r4 = 6 (**TOP50_6**: TUP +
  `hGRIND_even` 33558 + TUP2_1 + TDN + TRANS2_1 +
  CASCADE_POPFIN, A = β + 4); and band 4,
  8 ≤ r4 ≤ 134246 (**TOP50_BAND**, r4 = 2j₄,
  4 ≤ j₄ ≤ 67123: TUP + `hGRIND_even` 33558 +
  TUP2_1 + TDN + TUP onto
  `HC [47594; 9558; …] 67120 3 2 ((r4 − 6, 2) ::
  tail)`, whose pair grinds **cleanly** by
  CLEANG_even — the floor (r4 − 8)/2 + 1 ≤ 67120 is
  exactly r4 ≤ 134246 — then TRANS2_1 +
  CASCADE_POPFIN, A = r4 + β − 2).

No harness-caught correction this phase either:
the characterisation matched the Phase 46–49
pattern on the first full run (the streaming
walker of hsim49 is reused unchanged).

For r4 ≥ 134248 (j₄ ≥ 67124, i.e. TOP3-parameter
j ≥ 99729) the pair (r4 − 6, 2) at counter 67120
exceeds the CLEANG_even floor and the rounds take
the DIPDESC boundary a **fifth** time (hsim50
Part 3: the GRIND5 state and the
DIPGRIND (67120, r4 − 134246) landing both occur at
j = 99729, 99800, 120000). The fifth descent is
expected to be again a **new cascade with
different constants**, not the fourth one repeated,
so the bands remain finite parses rather than a
cycle induction in the current vocabulary.

What remains is the strictly smaller residual core:

> **TAIL2_END5**: for every j ≥ 67124 and β ≥ 2, the
> TOP4 state `HB [9558; 1285; 774; 112; 20; 0]
> 47594 1 67121 ((2 * j, 2) :: (1, 1) ::
> repeat (1, 2) (β − 1)) 1` reaches
> `HB pb A 1 (2 * β + 1) [] 1` for some pb, A
> with β ≤ A.

It is smaller than TAIL2_END4 on every axis: one
pair at one fixed TOP4 state (one full cycle below
the TOP3 state), and only the range j ≥ 99729 in
TOP3 parameters — the whole range
32606 ≤ j ≤ 99728 is proved. The core's range
shrank from [32606, ∞) to [99729, ∞); the band
width roughly doubled again (32606 → 99728).
Stated plainly: **TAIL2_END4 does NOT fall outright
in Phase 50 — it is PROVED for
32606 ≤ j ≤ 99728 and reduced, above that, to
TAIL2_END5**: via **`TAIL2_END4_of50`** and
**`ESC_ERA_LAW_50`**, and Loop.v Part 4k's
**`ESC_ITER_BIG8_50` / `ESC_ITER_BIG8_50_step`**,
**H_LOOP's ESC side now rests on TAIL2_END5
alone**. The reduction chain CASCADE_LANDING →
CASCADE_STAGE4_BIG → CASCADE_STAGE4_TAIL →
TAIL2_BIG → TAIL2_END → TAIL2_END2 → TAIL2_END3 →
TAIL2_END4 → TAIL2_END5 is fully mechanised. No
F-13: every Phase 50 segment statement was
machine-tested in hsim50.py before mechanisation.

**Mechanised (new file `rocq/Grind18.v`, 1333
lines; Loop.v 1461 lines).** `CASCADE50`,
`TOP50_TO_TOP4`, `TOP50_2`, `TOP50_4`, `TOP50_6`,
`TOP50_BAND`, the Definition `TAIL2_END5`,
`TAIL2_END4_of50`, `ESC_ERA_LAW_50`; Loop.v
Part 4k adds `ESC_ITER_BIG8_50` /
`ESC_ITER_BIG8_50_step`. Full clean rebuild of all
**thirty-three** files passes (~9 min); Grind18.v's
own 8 audits and Loop.v's 41 audits report "Closed
under the global context" (215 closed audits
across all thirty-three build logs, no Axioms
sections); no Admitted / Axiom / Parameter in the
22,551 lines of .v sources. The checkpointed
phase10 background run was not disturbed
(read-only checks only; its checkpoint/log
timestamps remain 2026-11-24).

**Phase 51 (2026-11-26): the TOP4 state's fifth
descent mechanised as a fixed parse; TAIL2_END5
proved for 67124 ≤ j ≤ 201372 and reduced to the
TOP5-state core TAIL2_END6.** Phase 50 left the
core TAIL2_END5 — the TOP4 totality at r4 = 2j,
j ≥ 67124, where the GRIND5 pair (r4 − 6, 2) at
counter 67120 exceeds the `CLEANG_even` floor
r4 ≤ 134246 and the rounds take the DIPDESC boundary
a fifth time. Phase 51 traces that fifth descent
in the new harness `rocq/hsim51.py` (**ALL PHASE 51
CHECKS PASS**: the 16-waypoint CASCADE51 chain
asserted verbatim, in order, at
(j, β) ∈ {(67124, 2), (67124, 3), (67125, 2),
(100000, 2), (201372, 2)}, including a junk-tail
probe proving the parse is tail-blind; the TOP5
finals asserted verbatim; the sixth fence — the
GRIND6 state and the DIPGRIND (134246, r5 − 268498)
landing — asserted at j = 201373 / 201374 / 210000;
a primitive-step audit) and finds the fifth descent
is again a **fixed parse, uniform in (j, β)** —
shorter than CASCADE50's 64 segments, because the
TOP4 frame's blocks happen to align so that two
DIPGRIND levels and one clean grind suffice:

- **TOP51_TO_TOP5**: TOP4's front (TUP +
  `hGRIND_even` 33558 + TUP2_1 + TDN + TUP) reaches
  GRIND5, and **DIPGRIND (67120, 2(j − 67123))**
  lands on the DIP5 spine `HC [47594; 9558; 1285;
  774; 112; 20; 0] 0 3 2 ((1, 2)^67120 ++ W)`,
  W = ((2(j − 67123), 2) :: (1, 1) :: (1, 2)^(β − 1)).
- **CASCADE51** (a fixed parse of 12 segments;
  every frame and counter a literal; stated for an
  **arbitrary tail w**): PX2A + PUSH + TDN + TUP
  onto [1285; 774; 112; 20; 0] (pair 47588), the
  DIPGRIND level (9556, 28476), PX2A onto
  [112; 20; 0], `hGRIND` 640, POP, pop12 9558,
  TUP + `hGRIND_even` 10199 onto the front of pair
  28474, TUP2_1 + TDN + TUP onto
  [10332; 112; 20; 0] (pair 28470), `CLEANG_even`
  14234, TRANS2_1 and pop12 67122, landing at the
  **TOP5 state**
  `HB [20403; 10332; 112; 20; 0] 95597 1
  134247 W`.
- **TOP5 closes by the size of r5 = 2(j − 67123)**:
  r5 = 2 (**TOP51_2**: TRANS2_1 + CASCADE_POPFIN,
  A = 134247 + β); r5 = 4 (**TOP51_4**: TUP +
  `hGRIND_even` 67121 + TRANS2_2 + CASCADE_POPFIN,
  A = β + 2); r5 = 6 (**TOP51_6**: TUP +
  `hGRIND_even` 67121 + TUP2_1 + TDN + TRANS2_1 +
  CASCADE_POPFIN, A = β + 4); and band 5,
  8 ≤ r5 ≤ 268498 (**TOP51_BAND**, r5 = 2j₅,
  4 ≤ j₅ ≤ 134249: TUP + `hGRIND_even` 67121 +
  TUP2_1 + TDN + TUP onto
  `HC [95597; 20403; …] 134246 3 2 ((r5 − 6, 2) ::
  tail)`, whose pair grinds **cleanly** by
  CLEANG_even — the floor (r5 − 8)/2 + 1 ≤ 134246 is
  exactly r5 ≤ 268498 — then TRANS2_1 +
  CASCADE_POPFIN, A = r5 + β − 2).

No harness-caught correction this phase either:
the characterisation matched the Phase 46–50
pattern on the first full run (the streaming
walker of hsim49/hsim50 is reused unchanged).

For r5 ≥ 268500 (j₅ ≥ 134250, i.e. TOP4-parameter
j ≥ 201373) the pair (r5 − 6, 2) at counter 134246
exceeds the CLEANG_even floor and the rounds take
the DIPDESC boundary a **sixth** time (hsim51
Part 3: the GRIND6 state and the
DIPGRIND (134246, r5 − 268498) landing both occur at
j = 201373, 201374, 210000). The sixth descent is
expected to be again a **new cascade with
different constants**, not the fifth one repeated,
so the bands remain finite parses rather than a
cycle induction in the current vocabulary.

What remains is the strictly smaller residual core:

> **TAIL2_END6**: for every j ≥ 134250 and β ≥ 2, the
> TOP5 state `HB [20403; 10332; 112; 20; 0]
> 95597 1 134247 ((2 * j, 2) :: (1, 1) ::
> repeat (1, 2) (β − 1)) 1` reaches
> `HB pb A 1 (2 * β + 1) [] 1` for some pb, A
> with β ≤ A.

It is smaller than TAIL2_END5 on every axis: one
pair at one fixed TOP5 state (one full cycle below
the TOP4 state), and only the range j ≥ 201373 in
TOP4 parameters — the whole range
67124 ≤ j ≤ 201372 is proved. The core's range
shrank from [67124, ∞) to [201373, ∞); the band
width roughly doubled again (67124 → 201372).
Stated plainly: **TAIL2_END5 does NOT fall outright
in Phase 51 — it is PROVED for
67124 ≤ j ≤ 201372 and reduced, above that, to
TAIL2_END6**: via **`TAIL2_END5_of51`** and
**`ESC_ERA_LAW_51`**, and Loop.v Part 4l's
**`ESC_ITER_BIG8_51` / `ESC_ITER_BIG8_51_step`**,
**H_LOOP's ESC side now rests on TAIL2_END6
alone**. The reduction chain CASCADE_LANDING →
CASCADE_STAGE4_BIG → CASCADE_STAGE4_TAIL →
TAIL2_BIG → TAIL2_END → TAIL2_END2 → TAIL2_END3 →
TAIL2_END4 → TAIL2_END5 → TAIL2_END6 is fully
mechanised. No F-14: every Phase 51 segment
statement was machine-tested in hsim51.py before
mechanisation.

**Mechanised (new file `rocq/Grind19.v`, 561
lines; Loop.v 1523 lines).** `CASCADE51`,
`TOP51_TO_TOP5`, `TOP51_2`, `TOP51_4`, `TOP51_6`,
`TOP51_BAND`, the Definition `TAIL2_END6`,
`TAIL2_END5_of51`, `ESC_ERA_LAW_51`; Loop.v
Part 4l adds `ESC_ITER_BIG8_51` /
`ESC_ITER_BIG8_51_step`. Full clean rebuild of all
**thirty-four** files passes (~10 min); Grind19.v's
own 8 audits and Loop.v's 43 audits report "Closed
under the global context" (225 closed audits
across all thirty-four build logs, no Axioms
sections); no Admitted / Axiom / Parameter in the
23,174 lines of .v sources. The checkpointed
phase10 background run was not disturbed
(read-only checks only; its checkpoint/log
timestamps remain 2026-11-24).

**Phase 52 (2026-11-26): the TOP5 state's sixth
descent mechanised as a fixed parse; TAIL2_END6
proved for 134250 ≤ j ≤ 457538 and reduced to the
TOP6-state core TAIL2_END7.** Phase 51 left the
core TAIL2_END6 — the TOP5 totality at r5 = 2j,
j ≥ 134250, where the GRIND6 pair (r5 − 6, 2) at
counter 134246 exceeds the `CLEANG_even` floor
r5 ≤ 268498 and the rounds take the DIPDESC boundary
a sixth time. Phase 52 traces that sixth descent
in the new harness `rocq/hsim52.py` (**ALL PHASE 52
CHECKS PASS**: the 232-waypoint CASCADE52 chain
asserted verbatim, in order, at
(j, β) ∈ {(134250, 2), (134250, 3), (134251, 2),
(200000, 2), (457538, 2)}, including a junk-tail
probe proving the parse is tail-blind; the TOP6
finals asserted verbatim; the seventh fence — the
GRIND7 state and the DIPGRIND (323286, r6 − 646578)
landing — asserted at j = 457539 / 457540 / 500000;
a primitive-step audit; the full (134250, 2) walk
also replayed step by step through the walker's own
macro/prim functions and classified into 229 lemma
applications with 0 unclassified runs) and finds
the sixth descent is again a **fixed parse, uniform
in (j, β)** — a long parse, comparable to CASCADE50
and much longer than CASCADE51:

- **TOP52_TO_TOP6**: TOP5's front (TUP +
  `hGRIND_even` 67121 + TUP2_1 + TDN + TUP) reaches
  GRIND6, and **DIPGRIND (134246, 2(j − 134249))**
  lands on the DIP6 spine `HC [95597; 20403; 10332;
  112; 20; 0] 0 3 2 ((1, 2)^134246 ++ W)`,
  W = ((2(j − 134249), 2) :: (1, 1) :: (1, 2)^(β − 1)).
- **CASCADE52** (a fixed parse of 227 steps;
  every frame and counter a literal; stated for an
  **arbitrary tail w**): 52 TUP, 33 TDN, 30 pop12,
  22 DIPGRIND levels — (20401, 54789), (110, 10106),
  (3, 6), (3, 2), (226, 9648), (12, 87), (32, 17),
  (3, 5), (3, 2), (474, 8694), (47, 204),
  (954, 6780), (101, 471), (3, 40), (3, 2), (13, 8),
  (208, 49), (33, 38), (3, 6), (3, 2), (1962, 2850),
  (245, 884) — 18 TUP2_1, 14 `hGRIND_even`, 11 PUSH,
  8 POP, 7 TRANS2_1, 4 `CLEANG_even`, 3 `CLEANG_odd`,
  2 `hGRIND` and 23 raw h-steps; it descends through
  the empty frame (four PX2B0 + PUSHX bottom
  excursions) and regrows a seven-block frame; the
  (20401, 54789) residue rides near the stack bottom
  through the whole parse and is consumed by the
  final `CLEANG_odd` 27390; landing at the
  **TOP6 state**
  `HB [23252; 3931; 2847; 569; 287; 14; 5] 175058 1
  323287 W`.
- **TOP6 closes by the size of r6 = 2(j − 134249)**:
  r6 = 2 (**TOP52_2**: TRANS2_1 + CASCADE_POPFIN,
  A = 323287 + β); r6 = 4 (**TOP52_4**: TUP +
  `hGRIND_even` 161641 + TRANS2_2 + CASCADE_POPFIN,
  A = β + 2); r6 = 6 (**TOP52_6**: TUP +
  `hGRIND_even` 161641 + TUP2_1 + TDN + TRANS2_1 +
  CASCADE_POPFIN, A = β + 4); and band 6,
  8 ≤ r6 ≤ 646578 (**TOP52_BAND**, r6 = 2j₆,
  4 ≤ j₆ ≤ 323289: TUP + `hGRIND_even` 161641 +
  TUP2_1 + TDN + TUP onto
  `HC [175058; 23252; …] 323286 3 2 ((r6 − 6, 2) ::
  tail)`, whose pair grinds **cleanly** by
  CLEANG_even — the floor (r6 − 8)/2 + 1 ≤ 323286 is
  exactly r6 ≤ 646578 — then TRANS2_1 +
  CASCADE_POPFIN, A = r6 + β − 2).

No harness-caught correction this phase: the
characterisation matched the Phase 46–51 pattern
on the first full run (the streaming walker of
hsim49 is reused unchanged).

For r6 ≥ 646580 (j₆ ≥ 323290, i.e. TOP5-parameter
j ≥ 457539) the pair (r6 − 6, 2) at counter 323286
exceeds the CLEANG_even floor and the rounds take
the DIPDESC boundary a **seventh** time (hsim52
Part 3: the GRIND7 state and the
DIPGRIND (323286, r6 − 646578) landing both occur at
j = 457539, 457540, 500000). The seventh descent is
expected to be again a **new cascade with
different constants**, not the sixth one repeated,
so the bands remain finite parses rather than a
cycle induction in the current vocabulary.

What remains is the strictly smaller residual core:

> **TAIL2_END7**: for every j ≥ 323290 and β ≥ 2, the
> TOP6 state `HB [23252; 3931; 2847; 569; 287; 14; 5]
> 175058 1 323287 ((2 * j, 2) :: (1, 1) ::
> repeat (1, 2) (β − 1)) 1` reaches
> `HB pb A 1 (2 * β + 1) [] 1` for some pb, A
> with β ≤ A.

It is smaller than TAIL2_END6 on every axis: one
pair at one fixed TOP6 state (one full cycle below
the TOP5 state), and only the range j ≥ 457539 in
TOP5 parameters — the whole range
134250 ≤ j ≤ 457538 is proved. The core's range
shrank from [134250, ∞) to [457539, ∞); the band
width roughly doubled again (134250 → 457538).
Stated plainly: **TAIL2_END6 does NOT fall outright
in Phase 52 — it is PROVED for
134250 ≤ j ≤ 457538 and reduced, above that, to
TAIL2_END7**: via **`TAIL2_END6_of52`** and
**`ESC_ERA_LAW_52`**, and Loop.v Part 4m's
**`ESC_ITER_BIG8_52` / `ESC_ITER_BIG8_52_step`**,
**H_LOOP's ESC side now rests on TAIL2_END7
alone**. The reduction chain CASCADE_LANDING →
CASCADE_STAGE4_BIG → CASCADE_STAGE4_TAIL →
TAIL2_BIG → TAIL2_END → TAIL2_END2 → TAIL2_END3 →
TAIL2_END4 → TAIL2_END5 → TAIL2_END6 → TAIL2_END7
is fully mechanised. No F-15: every Phase 52
segment statement was machine-tested in hsim52.py
before mechanisation.

**Mechanised (new file `rocq/Grind20.v`, 1745
lines; Loop.v 1586 lines).** `CASCADE52`,
`TOP52_TO_TOP6`, `TOP52_2`, `TOP52_4`, `TOP52_6`,
`TOP52_BAND`, the Definition `TAIL2_END7`,
`TAIL2_END6_of52`, `ESC_ERA_LAW_52`; Loop.v
Part 4m adds `ESC_ITER_BIG8_52` /
`ESC_ITER_BIG8_52_step`. Full clean rebuild of all
**thirty-five** files passes (~11 min); Grind20.v's
own 8 audits and Loop.v's 45 audits report "Closed
under the global context" (235 closed audits
across all thirty-five build logs, no Axioms
sections); no Admitted / Axiom / Parameter in the
24,982 lines of .v sources. The checkpointed
phase10 background run was not disturbed
(read-only checks only; its checkpoint/log
timestamps remain 2026-11-24).

**Phase 52 fix-up note (conversion stack
overflows).** The generated `Grind20.v` did not
compile as first written: three related stack
overflows, all from kernel conversions over large
`of_num_uint` numerals (unary depth ≳ 175000 at
the default stack), and none affecting any
statement. (i) The flat 227-step `CASCADE52` chain
overflowed near its final steps; the identical
step script is therefore split into the four
consecutive sub-lemmas `CASCADE52a` (steps 1–76),
`CASCADE52b` (77–152), `CASCADE52c` (153–226) and
`CASCADE52d` (step 227), composed by `CASCADE52`.
(ii) Step 227 alone (pop12 134248) forces the
conversions 40810 + 134248 = 175058 and
54791 + 2·134248 = 323287; `CASCADE52d` first
rewrites the goal's numerals to pop12's computed
form, the two equalities discharged by
`Nat.eqb_eq` + `vm_compute` (VM-cast conversion).
(iii) The `hGRIND_even` 161641 steps in
`TOP52_4` / `TOP52_6` / `TOP52_BAND` and two
`change N with (S (N−1))` steps in
`TAIL2_END6_of52` (N = 323290 / 323288) are
preceded by the same eqb/vm equality rewrites
(323286 → 2·161641 + 4, 175058 → S 175057). The
step scripts are otherwise verbatim; every lemma
statement is unchanged.

**Phase 53 (2026-11-26): the TOP6 state's seventh
descent mechanised as a fixed parse; TAIL2_END7
proved for 323290 ≤ j ≤ 969870 and reduced to the
TOP7-state core TAIL2_END8.** Phase 52 left the
core TAIL2_END7 — the TOP6 totality at r6 = 2j,
j ≥ 323290, where the GRIND7 pair (r6 − 6, 2) at
counter 323286 exceeds the `CLEANG_even` floor
r6 ≤ 646578 and the rounds take the DIPDESC boundary
a seventh time. Phase 53 traces that seventh descent
in the new harness `rocq/hsim53.py` (**ALL PHASE 53
CHECKS PASS**: the 344-waypoint CASCADE53 chain
asserted verbatim, in order, at
(j, β) ∈ {(323290, 2), (323290, 3), (323291, 2),
(400000, 2), (969870, 2)}, including a junk-tail
probe proving the parse is tail-blind; the TOP7
finals asserted verbatim; the eighth fence — the
GRIND8 state and the DIPGRIND (646578, r7 − 1293162)
landing — asserted at j = 969871 / 969872 / 1000000;
a primitive-step audit; the full (323290, 2) walk
also replayed step by step through the walker's own
macro/prim functions and classified into 345 lemma
applications with 0 unclassified runs — the
classifier itself first validated by exact
reproduction of the Phase 52 classified chain,
229 steps, 0 mismatches) and finds
the seventh descent is again a **fixed parse, uniform
in (j, β)** — the longest parse yet:

- **TOP53_TO_TOP7**: TOP6's front (TUP +
  `hGRIND_even` 161641 + TUP2_1 + TDN + TUP) reaches
  GRIND7, and **DIPGRIND (323286, 2(j − 323289))**
  lands on the DIP7 spine `HC [175058; 23252; 3931;
  2847; 569; 287; 14; 5] 0 3 2 ((1, 2)^323286 ++ W)`,
  W = ((2(j − 323289), 2) :: (1, 1) :: (1, 2)^(β − 1)).
- **CASCADE53** (a fixed parse of 337 steps;
  every frame and counter a literal; stated for an
  **arbitrary tail w**): 74 TUP, 49 TDN, 49 pop12,
  34 DIPGRIND levels — (23250, 128552),
  (50436, 27674), (567, 24959), (12, 257),
  (32, 187), (3, 5), (3, 2), (74, 33), (3, 37),
  (3, 2), (13, 5), (1172, 22609), (110, 503),
  (3, 6), (3, 2), (226, 45), (12, 87), (32, 17),
  (3, 5), (3, 2), (2394, 17815), (302, 1040),
  (3, 37), (3, 2), (13, 5), (4794, 8221),
  (613, 2203), (18, 298), (18, 2), (43, 206),
  (3, 6), (3, 2), (92, 16), (12, 20) — 27 TUP2_1,
  20 `hGRIND_even`, 18 PUSH, 15 POP, 12 PX2A,
  9 PUSHX, 6 PX2Bgen, 6 TRANS2_1, 5 PX2B0,
  5 `CLEANG_odd`, 4 `CLEANG_even`, 3 PX2A0 and
  1 `hGRIND`; it regrows a nine-block frame;
  landing at the **TOP7 state**
  `HB [109099; 62236; 6030; 630; 191; 113; 33;
  19; 0] 350961 1 646579 W`.
- **TOP7 closes by the size of r7 = 2(j − 323289)**:
  r7 = 2 (**TOP53_2**: TRANS2_1 + CASCADE_POPFIN,
  A = 646579 + β); r7 = 4 (**TOP53_4**: TUP +
  `hGRIND_even` 323287 + TRANS2_2 + CASCADE_POPFIN,
  A = β + 2); r7 = 6 (**TOP53_6**: TUP +
  `hGRIND_even` 323287 + TUP2_1 + TDN + TRANS2_1 +
  CASCADE_POPFIN, A = β + 4); and band 7,
  8 ≤ r7 ≤ 1293162 (**TOP53_BAND**, r7 = 2j₇,
  4 ≤ j₇ ≤ 646581: TUP + `hGRIND_even` 323287 +
  TUP2_1 + TDN + TUP onto
  `HC [350961; 109099; …] 646578 3 2 ((r7 − 6, 2) ::
  tail)`, whose pair grinds **cleanly** by
  CLEANG_even — the floor (r7 − 8)/2 + 1 ≤ 646578 is
  exactly r7 ≤ 1293162 — then TRANS2_1 +
  CASCADE_POPFIN, A = r7 + β − 2).

No harness-caught correction this phase: the
characterisation matched the Phase 46–52 pattern
on the first full run (the streaming walker of
hsim49 is reused unchanged; the lemma-level
classifier was validated against the Phase 52
chain before use).

For r7 ≥ 1293164 (j₇ ≥ 646582, i.e. TOP6-parameter
j ≥ 969871) the pair (r7 − 6, 2) at counter 646578
exceeds the CLEANG_even floor and the rounds take
the DIPDESC boundary an **eighth** time (hsim53
Part 3: the GRIND8 state and the
DIPGRIND (646578, r7 − 1293162) landing both occur at
j = 969871, 969872, 1000000). The eighth descent is
expected to be again a **new cascade with
different constants**, not the seventh one repeated,
so the bands remain finite parses rather than a
cycle induction in the current vocabulary.

What remains is the strictly smaller residual core:

> **TAIL2_END8**: for every j ≥ 646582 and β ≥ 2, the
> TOP7 state `HB [109099; 62236; 6030; 630; 191; 113;
> 33; 19; 0]
> 350961 1 646579 ((2 * j, 2) :: (1, 1) ::
> repeat (1, 2) (β − 1)) 1` reaches
> `HB pb A 1 (2 * β + 1) [] 1` for some pb, A
> with β ≤ A.

It is smaller than TAIL2_END7 on every axis: one
pair at one fixed TOP7 state (one full cycle below
the TOP6 state), and only the range j ≥ 969871 in
TOP6 parameters — the whole range
323290 ≤ j ≤ 969870 is proved. The core's range
shrank from [323290, ∞) to [969871, ∞); the band
width roughly doubled again (323290 → 969870).
Stated plainly: **TAIL2_END7 does NOT fall outright
in Phase 53 — it is PROVED for
323290 ≤ j ≤ 969870 and reduced, above that, to
TAIL2_END8**: via **`TAIL2_END7_of53`** and
**`ESC_ERA_LAW_53`**, and Loop.v Part 4n's
**`ESC_ITER_BIG8_53` / `ESC_ITER_BIG8_53_step`**,
**H_LOOP's ESC side now rests on TAIL2_END8
alone**. The reduction chain CASCADE_LANDING →
CASCADE_STAGE4_BIG → CASCADE_STAGE4_TAIL →
TAIL2_BIG → TAIL2_END → TAIL2_END2 → TAIL2_END3 →
TAIL2_END4 → TAIL2_END5 → TAIL2_END6 → TAIL2_END7
→ TAIL2_END8
is fully mechanised. No F-16: every Phase 53
segment statement was machine-tested in hsim53.py
before mechanisation.

**Mechanised (new file `rocq/Grind21.v`, 2424
lines; Loop.v 1650 lines).** `CASCADE53`,
`TOP53_TO_TOP7`, `TOP53_2`, `TOP53_4`, `TOP53_6`,
`TOP53_BAND`, the Definition `TAIL2_END8`,
`TAIL2_END7_of53`, `ESC_ERA_LAW_53`; Loop.v
Part 4n adds `ESC_ITER_BIG8_53` /
`ESC_ITER_BIG8_53_step`. Full clean rebuild of all
**thirty-six** files passes (~22 min); Grind21.v's
own 8 audits and Loop.v's 47 audits report "Closed
under the global context" (245 closed audits
across all thirty-six build logs, no Axioms
sections); no Admitted / Axiom / Parameter in the
27,470 lines of .v sources. The checkpointed
phase10 background run was not disturbed
(read-only checks only; its checkpoint/log
timestamps remain 2026-11-24).

**Phase 53 fix-up note (conversion stack
overflows, second generation).** The Phase 52
lessons were applied proactively — CASCADE53 was
split into seven sub-lemmas from the start
(CASCADE53a–f of 56 steps each and CASCADE53g
isolating the pop12 323288 landing, with the
CASCADE52d-style eqb/vm rewrites), and the
hGRIND_even steps in the front and closings carry
the eqb/vm numeral rewrites — yet three further
overflow sites appeared at this phase's doubled
scale, all fixed without changing any statement.
(i) The inline `replace … by (eqb/vm …)` form for
the front's hGRIND_even 161641 step stack-overflowed
deterministically inside the long hsteps_trans
chain (the identical text compiles standalone);
the numeral identities are therefore factored
into standalone lemmas `NUM53a`–`NUM53d`, proved
once in a small context, and the step blocks use
plain `rewrite`. (ii) The S-form conversions of
the closing lemmas' applies (sTRANS2_1 in
TOP53_2 at S (S 646578); sTUP's (646579 − 1);
sTUP2_1's S 646577; hTRANS2_2's S (S 646577))
overflow at unary depth ~646579; the goals'
numerals are first rewritten to the lemmas'
computed forms via further standalone identities
`NUM53e`–`NUM53r`. (iii) The same factored-identity
treatment replaces the remaining inline
eqb/vm steps in `TAIL2_END7_of53` and in
TOP53_BAND's floor argument (NUM53p/q/r). The
step scripts are otherwise verbatim; every lemma
statement is unchanged.

**Phase 54 (2026-11-26): the TOP7 state's eighth
descent mechanised as a fixed parse; TAIL2_END8
proved for 646582 ≤ j ≤ 2072506 and reduced to the
TOP8-state core TAIL2_END9.** Phase 53 left the
core TAIL2_END8 — the TOP7 totality at r7 = 2j,
j ≥ 646582, where the GRIND8 pair (r7 − 6, 2) at
counter 646578 exceeds the `CLEANG_even` floor
r7 ≤ 1293162 and the rounds take the DIPDESC boundary
an eighth time. Phase 54 traces that eighth descent
in the new harness `rocq/hsim54.py` (**ALL PHASE 54
CHECKS PASS**: the 183-waypoint CASCADE54 chain
asserted verbatim, in order, at
(j, β) ∈ {(646582, 2), (646582, 3), (646583, 2),
(800000, 2), (2072506, 2)}, including a junk-tail
probe proving the parse is tail-blind; the TOP8
finals asserted verbatim; the ninth fence — the
GRIND9 state and the DIPGRIND (1425922, r8 − 2851850)
landing — asserted at j = 2072507 / 2072508 /
2200000; a primitive-step audit; the full
(646582, 2) walk also replayed step by step through
the walker's own macro/prim functions and classified
into 184 lemma applications with 0 unclassified
runs — the classifier itself first validated by
exact reproduction of the Phase 53 classified
chain, 345 steps, 0 mismatches) and finds
the eighth descent is again a **fixed parse, uniform
in (j, β)** — and a shorter one:

- **TOP54_TO_TOP8**: TOP7's front (TUP +
  `hGRIND_even` 323287 + TUP2_1 + TDN + TUP) reaches
  GRIND8, and **DIPGRIND (646578, 2(j − 646581))**
  lands on the DIP8 spine `HC [350961; 109099;
  62236; 6030; 630; 191; 113; 33; 19; 0] 0 3 2
  ((1, 2)^646578 ++ W)`,
  W = ((2(j − 646581), 2) :: (1, 1) ::
  (1, 2)^(β − 1)).
- **CASCADE54** (a fixed parse of 176 steps —
  shorter than CASCADE53's 337; every frame and
  counter a literal; stated for an **arbitrary
  tail w**): 78 primitive steps (26 TDN, 13 TUP2_1,
  11 PUSH, 9 POP, 7 PX2A, 3 PX2B0, 3 PX2Bgen,
  3 PUSHX, 2 TRANS2_1, 1 PX2A0), 39 TUP, 26 pop12,
  16 DIPGRIND levels — (109097, 132761),
  (6028, 50174), (189, 246), (31, 45), (3, 5),
  (3, 2), (12062, 26044), (427, 5415), (46, 167),
  (1026, 3357), (51, 423), (51, 2), (109, 199),
  (3, 39), (3, 2), (13, 7) — 10 `hGRIND_even`,
  5 `CLEANG_odd` (18, 79, 95, 1674, 66376) and
  2 `CLEANG_even` (119, 13018); it regrows a
  seven-block frame — the frame **shrinks** from
  nine blocks to seven; landing at the **TOP8
  state** `HB [135142; 27487; 14322; 1260; 147;
  20; 0] 864782 1 1425923 W`.
- **TOP8 closes by the size of r8 = 2(j − 646581)**:
  r8 = 2 (**TOP54_2**: TRANS2_1 + CASCADE_POPFIN,
  A = 1425923 + β); r8 = 4 (**TOP54_4**: TUP +
  `hGRIND_even` 712959 + TRANS2_2 + CASCADE_POPFIN,
  A = β + 2); r8 = 6 (**TOP54_6**: TUP +
  `hGRIND_even` 712959 + TUP2_1 + TDN + TRANS2_1 +
  CASCADE_POPFIN, A = β + 4); and band 8,
  8 ≤ r8 ≤ 2851850 (**TOP54_BAND**, r8 = 2j₈,
  4 ≤ j₈ ≤ 1425925: TUP + `hGRIND_even` 712959 +
  TUP2_1 + TDN + TUP onto
  `HC [864782; 135142; …] 1425922 3 2 ((r8 − 6, 2) ::
  tail)`, whose pair grinds **cleanly** by
  CLEANG_even — the floor (r8 − 8)/2 + 1 ≤ 1425922 is
  exactly r8 ≤ 2851850 — then TRANS2_1 +
  CASCADE_POPFIN, A = r8 + β − 2).

No harness-caught correction this phase: the
characterisation matched the Phase 46–53 pattern
on the first full run (the streaming walker of
hsim49 is reused unchanged; the lemma-level
classifier was validated against the Phase 53
chain before use). Two band-boundary values were
corrected during characterisation (digit
transpositions in hand-copied constants); the
machine-verified boundary is r8 ≤ 2851850,
i.e. TOP7-parameter j ≤ 2072506, with the fence
at j = 2072507.

For r8 ≥ 2851852 (j₈ ≥ 1425926, i.e. TOP7-parameter
j ≥ 2072507) the pair (r8 − 6, 2) at counter 1425922
exceeds the CLEANG_even floor and the rounds take
the DIPDESC boundary a **ninth** time (hsim54
Part 3: the GRIND9 state and the
DIPGRIND (1425922, r8 − 2851850) landing both occur
at j = 2072507, 2072508, 2200000). The ninth descent
is expected to be again a **new cascade with
different constants**, not the eighth one repeated,
so the bands remain finite parses rather than a
cycle induction in the current vocabulary.

What remains is the strictly smaller residual core:

> **TAIL2_END9**: for every j ≥ 1425926 and β ≥ 2, the
> TOP8 state `HB [135142; 27487; 14322; 1260; 147;
> 20; 0]
> 864782 1 1425923 ((2 * j, 2) :: (1, 1) ::
> repeat (1, 2) (β − 1)) 1` reaches
> `HB pb A 1 (2 * β + 1) [] 1` for some pb, A
> with β ≤ A.

It is smaller than TAIL2_END8 on every axis: one
pair at one fixed TOP8 state (one full cycle below
the TOP7 state), and only the range j ≥ 2072507 in
TOP7 parameters — the whole range
646582 ≤ j ≤ 2072506 is proved. The core's range
shrank from [646582, ∞) to [2072507, ∞); the band
width roughly tripled (646582 → 2072506).
Stated plainly: **TAIL2_END8 does NOT fall outright
in Phase 54 — it is PROVED for
646582 ≤ j ≤ 2072506 and reduced, above that, to
TAIL2_END9**: via **`TAIL2_END8_of54`** and
**`ESC_ERA_LAW_54`**, and Loop.v Part 4o's
**`ESC_ITER_BIG8_54` / `ESC_ITER_BIG8_54_step`**,
**H_LOOP's ESC side now rests on TAIL2_END9
alone**. The reduction chain CASCADE_LANDING →
CASCADE_STAGE4_BIG → CASCADE_STAGE4_TAIL →
TAIL2_BIG → TAIL2_END → TAIL2_END2 → TAIL2_END3 →
TAIL2_END4 → TAIL2_END5 → TAIL2_END6 → TAIL2_END7
→ TAIL2_END8 → TAIL2_END9
is fully mechanised. No F-17: every Phase 54
segment statement was machine-tested in hsim54.py
before mechanisation.

**Mechanised (new file `rocq/Grind22.v`, 1582
lines; Loop.v 1715 lines).** `CASCADE54`,
`TOP54_TO_TOP8`, `TOP54_2`, `TOP54_4`, `TOP54_6`,
`TOP54_BAND`, the Definition `TAIL2_END9`,
`TAIL2_END8_of54`, `ESC_ERA_LAW_54`; Loop.v
Part 4o adds `ESC_ITER_BIG8_54` /
`ESC_ITER_BIG8_54_step`. Full clean rebuild of all
**thirty-seven** files passes (~17 min);
Grind22.v's own 8 audits and Loop.v's 49 audits
report "Closed under the global context"
(255 closed audits across all thirty-seven
build logs, no Axioms sections); no Admitted /
Axiom / Parameter in the 29,117 lines of .v
sources. The checkpointed phase10 background run
was not disturbed (read-only checks only; its
checkpoint/log timestamps remain 2026-11-24).

**Phase 54 fix-up note (conversion stack
overflows, third generation).** The Phase 52/53
lessons were applied proactively — CASCADE54 was
split into five sub-lemmas from the start
(CASCADE54a–c of 44 steps each, CASCADE54d of 43
and CASCADE54e isolating the pop12 646580
landing, with the
eqb/vm numeral identities factored into standalone
lemmas `NUM54a`–`r`) — yet three further overflow
classes appeared at this phase's doubled scale,
all fixed without changing any statement.
(i) The repeat-list identity produced by step 1's
hPX2A (`(1, 1) :: repeat (1, 2) 646580` against
`(1, 1) :: (1, 2) :: (1, 2) ::
repeat (1, 2) 646578`) overflows by bare
`reflexivity` inside this file's environment
(the identical text compiles standalone); it is
factored into the standalone lemma `REP54a`,
proved by rewriting with the S(S n) identity
`NUM54ss` (646580 = S (S 646578)) first.
(ii) `apply hXXX` with the constructor's
arguments left as existential variables makes
evarconv thrash for minutes and then overflow
(measured: the bare `apply hPX2A` exceeds 120 s
where the explicit application takes 5 s); the
five primitive constructors (PX2A, PX2A0, PX2B0,
PX2Bgen, PUSHX) are emitted by the generator as
fully explicit
`exact (hsteps_step _ _ _ (hXXX …) (hsteps_refl _))`
terms with all arguments given. (iii) The closed
multiplication conversions of the large
DIPGRIND / `hGRIND_even` / CLEANG steps
(2·A + r with A ≥ 20000: DIPGRIND (109097,
132761), `hGRIND_even` 109098, CLEANG_odd 66376)
recurse to depth ~A and overflow; the identities
are factored into standalone lemmas
`NUM54X1`–`X4` (eqb/vm proofs) and rewritten in
the step blocks, so the applies meet the lemmas'
arithmetic forms syntactically. A related
environment fact, recorded for later phases:
`lia` cannot reify `of_num_uint` atoms ≳ 646578
in closed goals here (it fails with "Cannot find
witness" on e.g. `1 <= 646578`); closed side
goals are discharged by `closearith` (the
`Nat.leb_le` fallback), as Phase 53 already did.
Harness-side: the walkers must keep the full
macro set — dropping `try_hgrind` (whose span can
strictly contain classifier steps, at cascade
steps 137–139) makes the DIPGRIND rounds
decompose into residue-accumulating primitives
(30M steps ≈ 23 rounds). And at this phase's
scale the every-primitive awalk of hsim53 is too
slow (each word step on a spine-carrying config
costs O(spine)), so check_chain walks at swalk's
segment granularity — exactly the granularity
the classifier segmented the walk at — tolerates
a segment jump over intermediate waypoints, and
verifies each skipped waypoint by a lemma-level
replay (the classifier stepper, inlined into
hsim54.py) from the last matched waypoint. The
suite was run piecewise (per chain and per part)
after the runtime repeatedly reaped long
detached jobs; every part passed. The step
scripts are otherwise verbatim; every lemma
statement is unchanged.

**Phase 55 (2026-11-26): the TOP8 state's ninth
descent mechanised as a fixed parse; TAIL2_END9
proved for 1425926 ≤ j ≤ 4277778 and reduced to the
TOP9-state core TAIL2_END10.** Phase 54 left the
core TAIL2_END9 — the TOP8 totality at r8 = 2j,
j ≥ 1425926, where the GRIND9 pair (r8 − 6, 2) at
counter 1425922 exceeds the `CLEANG_even` floor
r8 ≤ 2851850 and the rounds take the DIPDESC boundary
a ninth time. Phase 55 traces that ninth descent
in the new harness `rocq/hsim55.py` (**ALL PHASE 55
CHECKS PASS**: the 24-waypoint CASCADE55 chain
asserted verbatim, in order, at
(j, β) ∈ {(1425926, 2), (1425926, 3), (1425927, 2),
(2000000, 2), (4277778, 2)}, including a junk-tail
probe from the DIP9 spine proving the parse is
tail-blind; the TOP9 finals asserted verbatim; the
tenth fence — the GRIND10 state and the
DIPGRIND (2851850, 2j9 − 5703706) landing — asserted
at TOP8 j = 4277779 / 4277780 / 4500000; a
primitive-step audit; the classifier itself first
validated by exact reproduction of the Phase 54
classified chain, 184 steps, 0 mismatches) and finds
the ninth descent is again a **fixed parse, uniform
in (j, β)** — and by far the shortest one yet:

- **TOP55_TO_TOP9**: TOP8's front (TUP +
  `hGRIND_even` 712959 + TUP2_1 + TDN + TUP) reaches
  GRIND9, and **DIPGRIND (1425922, 2(j − 1425925))**
  lands on the DIP9 spine `HC [864782; 135142;
  27487; 14322; 1260; 147; 20; 0] 0 3 2
  ((1, 2)^1425922 ++ W)`,
  W = ((2(j − 1425925), 2) :: (1, 1) ::
  (1, 2)^(β − 1)).
- **CASCADE55** (a fixed parse of only 17 steps —
  against CASCADE54's 176 and CASCADE53's 337;
  every frame and counter a literal; stated for an
  **arbitrary tail w**): 8 primitive steps
  (2 PX2A, 2 TDN, 1 PUSHX, 1 POP, 1 TUP2_1,
  1 TRANS2_1), 3 TUP, 2 pop12, a SINGLE DIPGRIND
  level — (135140, 594496) — 2 `hGRIND_even`
  (13741, 148884) and 1 `CLEANG_even` (297244);
  it regrows a six-block frame — the frame
  **shrinks** from seven blocks to six; landing at
  the **TOP9 state** `HB [297773; 149464; 1260;
  147; 20; 0] 2020419 1 2851851 W`.
- **TOP9 closes by the size of r9 = 2(j − 1425925)**:
  r9 = 2 (**TOP55_2**: TRANS2_1 + CASCADE_POPFIN,
  A = 2851851 + β); r9 = 4 (**TOP55_4**: TUP +
  `hGRIND_even` 1425923 + TRANS2_2 + CASCADE_POPFIN,
  A = β + 2); r9 = 6 (**TOP55_6**: TUP +
  `hGRIND_even` 1425923 + TUP2_1 + TDN + TRANS2_1 +
  CASCADE_POPFIN, A = β + 4); and band 9,
  8 ≤ r9 ≤ 5703706 (**TOP55_BAND**, r9 = 2j9,
  4 ≤ j9 ≤ 2851853: TUP + `hGRIND_even` 1425923 +
  TUP2_1 + TDN + TUP onto
  `HC [2020419; 297773; …] 2851850 3 2 ((r9 − 6, 2) ::
  tail)`, whose pair grinds **cleanly** by
  CLEANG_even — the floor (r9 − 8)/2 + 1 ≤ 2851850 is
  exactly r9 ≤ 5703706 — then TRANS2_1 +
  CASCADE_POPFIN, A = r9 + β − 2).

No harness-caught correction this phase: the
characterisation matched the Phase 46–54 pattern
on the first full run (the streaming walker of
hsim49 is reused unchanged; the lemma-level
classifier was validated against the Phase 54
chain before use).

For r9 ≥ 5703708 (j9 ≥ 2851854, i.e. TOP8-parameter
j ≥ 4277779) the pair (r9 − 6, 2) at counter 2851850
exceeds the CLEANG_even floor and the rounds take
the DIPDESC boundary a **tenth** time (hsim55
Part 3: the GRIND10 state and the
DIPGRIND (2851850, r9 − 5703706) landing both occur
at TOP8 j = 4277779, 4277780, 4500000). The tenth
descent is expected to be again a **new cascade
with different constants**, not the ninth one
repeated, so the bands remain finite parses rather
than a cycle induction in the current vocabulary.

What remains is the strictly smaller residual core:

> **TAIL2_END10**: for every j ≥ 2851854 and β ≥ 2,
> the TOP9 state `HB [297773; 149464; 1260; 147;
> 20; 0]
> 2020419 1 2851851 ((2 * j, 2) :: (1, 1) ::
> repeat (1, 2) (β − 1)) 1` reaches
> `HB pb A 1 (2 * β + 1) [] 1` for some pb, A
> with β ≤ A.

It is smaller than TAIL2_END9 on every axis: one
pair at one fixed TOP9 state (one full cycle below
the TOP8 state), and only the range j ≥ 4277779 in
TOP8 parameters — the whole range
1425926 ≤ j ≤ 4277778 is proved. The core's range
shrank from [1425926, ∞) to [4277779, ∞); the band
width roughly doubled again (1425926 → 4277778).
Stated plainly: **TAIL2_END9 does NOT fall outright
in Phase 55 — it is PROVED for
1425926 ≤ j ≤ 4277778 and reduced, above that, to
TAIL2_END10**: via **`TAIL2_END9_of55`** and
**`ESC_ERA_LAW_55`**, and Loop.v Part 4p's
**`ESC_ITER_BIG8_55` / `ESC_ITER_BIG8_55_step`**,
**H_LOOP's ESC side now rests on TAIL2_END10
alone**. The reduction chain CASCADE_LANDING →
CASCADE_STAGE4_BIG → CASCADE_STAGE4_TAIL →
TAIL2_BIG → TAIL2_END → TAIL2_END2 → TAIL2_END3 →
TAIL2_END4 → TAIL2_END5 → TAIL2_END6 → TAIL2_END7
→ TAIL2_END8 → TAIL2_END9 → TAIL2_END10
is fully mechanised. No F-17: every Phase 55
segment statement was machine-tested in hsim55.py
before mechanisation.

**Mechanised (new file `rocq/Grind23.v`, 730
lines; Loop.v 1782 lines).** `CASCADE55`,
`TOP55_TO_TOP9`, `TOP55_2`, `TOP55_4`, `TOP55_6`,
`TOP55_BAND`, the Definition `TAIL2_END10`,
`TAIL2_END9_of55`, `ESC_ERA_LAW_55`; Loop.v
Part 4p adds `ESC_ITER_BIG8_55` /
`ESC_ITER_BIG8_55_step`. Full clean rebuild of all
**thirty-eight** files passes (completed
2026-11-26 06:54 UTC; the first attempt was killed
by a runtime sweep at Grind22 and finished by a
resumable restart, and a clean-copy rebuild of the
submission package reproduced all thirty-eight
.vo byte sizes identically);
Grind23.v's own 8 audits and Loop.v's 51 audits
report "Closed under the global context"
(265 closed audits across all thirty-eight
build logs, no Axioms sections); no Admitted /
Axiom / Parameter in the 29,914 lines of .v
sources. The checkpointed phase10 background run
was not disturbed (read-only checks only; its
checkpoint/log timestamps remain 2026-11-24).

**Phase 55 fix-up note (conversion stack
overflows, fourth generation).** The Phase 52–54
lessons were applied from the start — CASCADE55
was split into four sub-lemmas (CASCADE55a of
steps 1–8, CASCADE55b isolating the pop12 135142
step with its eqb/vm numeral replaces,
CASCADE55c of steps 10–16, CASCADE55d isolating
the pop12 1425924 landing), the numeral identities
factored into standalone lemmas `NUM55a`–`u3` plus
the closed-multiplication identities
`NUM55X1`–`X9`, the five primitive constructors
emitted as fully explicit exact terms, and closed
side goals discharged by `closearith`. One
further overflow appeared, at the doubled scale,
fixed without changing any statement: in
`TOP55_4` the TRANS2_2 step's intermediate config
was stated with the atom numerals 2851851 /
2020419 while the preceding rewrites (NUM55i,
NUM55j, NUM55b) had put the goal into S-form
(S (S 2851849), S 2020418); unifying the stated
config against the rewritten goal then recursed
to depth 2851851 and overflowed (the identical
pattern at depth 1425923 in Phase 54's TOP54_4
still passed — the conversion ceiling for this
shape lies between the two). The fix is to state
the intermediate config in the same S-forms the
rewrites produce. Harness-side: the classifier's
full-chain extraction must not accumulate
DONE-walk configs at this scale (the first
fence probe was OOM-killed building ~2.85M-pair
config lists); the fence check streams the walk
with early stop, as hsim55.py's Part 3 does. The
suite was run piecewise — per chain, per part and
per span — after the runtime repeatedly reaped
long detached jobs: two CASCADE55 spans (the
DIPGRIND level span and the CLEANG_even span) are
traversed by the walker as primitive crawls of
270,280 and ~594,490 records at ~3.7 ms/record on
the ~1.43M-pair spine, so each walk was sliced at
the canonical waypoints plus predicted mid-span
configurations, with every skipped waypoint still
verified by lemma-level replay; 192 span jobs,
all logged OK (the assembled results are in
`build-logs-55/hsim55-parts-summary.txt`). The step
scripts are otherwise verbatim; every lemma statement is
unchanged.

**Phase 56 (2026-11-27): the TOP9 state's tenth
descent mechanised as a fixed parse; TAIL2_END10
proved for 2851854 ≤ j ≤ 8789330 and reduced to the
TOP10-state core TAIL2_END11.** Phase 55 left the
core TAIL2_END10 — the TOP9 totality at r9 = 2j,
j ≥ 2851854, where the GRIND10 pair (r9 − 6, 2) at
counter 2851850 exceeds the `CLEANG_even` floor
r9 ≤ 5703706 and the rounds take the DIPDESC boundary
a tenth time. Phase 56 traces that tenth descent
in the new harness `rocq/hsim56.py` (the classifier
first validated by exact reproduction of the
Phase 55 classified chain, 25 steps, 0 mismatches;
the full classified chain at (2851854, 2) is 807
steps to the era landing, and the cascade steps
7–805 are label- and target-identical at β = 3 —
the parse is (j, β)-uniform; the TOP10 finals
asserted verbatim at eight (j10, β) points
including the band edge j10 = 5937477,
A = 11874954; the eleventh fence — the GRIND11
state and the DIPGRIND (5937474, 2j − 11874954)
landing — asserted at j10 = 5937478 / 5937479 /
6148147; the TOP9 → DIP10-spine front segments
asserted at five (j, β) points; a primitive-step
audit. The canonical 799-waypoint chain walk and
the junk-tail probe run as checkpointed slice
queues — `phase56-work/jobs/` and `jobs-junk/` —
and were still in progress when this document was
assembled: canon-C01's first 150,000-record cycle
matched 4/25 targets inside the DIPGRIND
(297771, 1424871) crawl span and checkpointed;
the assembled evidence is in
`build-logs-56/hsim56-parts-summary.txt`. The
mechanisation below does not depend on that
queue: every CASCADE56 step statement was fixed
by the streaming classifier chains at β = 2 and
β = 3 before generation, and the file is
kernel-verified) and finds the tenth descent is
again a **fixed parse, uniform in (j, β)** — this
time a long one:

- **TOP56_TO_TOP10**: TOP9's front (TUP +
  `hGRIND_even` 1425923 + TUP2_1 + TDN + TUP) reaches
  GRIND10, and **DIPGRIND (2851850, 2(j − 2851853))**
  lands on the DIP10 spine `HC [2020419; 297773;
  149464; 1260; 147; 20; 0] 0 3 2
  ((1, 2)^2851850 ++ W)`,
  W = ((2(j − 2851853), 2) :: (1, 1) ::
  (1, 2)^(β − 1)).
- **CASCADE56** (a fixed parse of 799 steps —
  against CASCADE55's 17 and CASCADE54's 176;
  a full-stack unwind in the CASCADE50/52 style;
  every frame and counter a literal; stated for an
  **arbitrary tail w**): 182 TUP, 117 TDN,
  99 pop12, 81 DIPGRIND, 64 TUP2_1,
  51 `hGRIND_even`, 46 PUSH, 37 PX2A, 31 TRANS2_1,
  21 PUSHX, 21 POP, 20 `CLEANG_even`,
  10 `CLEANG_odd`, 9 PX2B0, 8 PX2Bgen, 6 PX2A0,
  4 `hGRIND`; it regrows an eleven-block frame —
  the frame **grows** from six blocks to eleven;
  landing at the **TOP10 state** `HB [652285;
  206767; 138671; 25145; 13306; 4643; 2871; 335;
  235; 42; 19] 4042956 1 5937475 W`.
- **TOP10 closes by the size of r10 = 2(j − 2851853)**:
  r10 = 2 (**TOP56_2**: TRANS2_1 + CASCADE_POPFIN,
  A = 5937475 + β); r10 = 4 (**TOP56_4**: TUP +
  `hGRIND_even` 2968735 + TRANS2_2 + CASCADE_POPFIN,
  A = β + 2); r10 = 6 (**TOP56_6**: TUP +
  `hGRIND_even` 2968735 + TUP2_1 + TDN + TRANS2_1 +
  CASCADE_POPFIN, A = β + 4); and band 10,
  8 ≤ r10 ≤ 11874954 (**TOP56_BAND**, r10 = 2j10,
  4 ≤ j10 ≤ 5937477: TUP + `hGRIND_even` 2968735 +
  TUP2_1 + TDN + TUP onto
  `HC [4042956; 652285; …] 5937474 3 2 ((r10 − 6, 2) ::
  tail)`, whose pair grinds **cleanly** by
  CLEANG_even — the floor (r10 − 8)/2 + 1 ≤ 5937474 is
  exactly r10 ≤ 11874954 — then TRANS2_1 +
  CASCADE_POPFIN, A = r10 + β − 2).

No harness-caught correction this phase: the
characterisation matched the Phase 46–55 pattern
(the streaming walker of hsim49 is reused; the
lemma-level classifier was validated against the
Phase 55 chain before use).

For r10 ≥ 11874956 (j10 ≥ 5937478, i.e.
TOP9-parameter j ≥ 8789331) the pair (r10 − 6, 2)
at counter 5937474 exceeds the CLEANG_even floor
and the rounds take the DIPDESC boundary an
**eleventh** time (hsim56 finals: the GRIND11
state and the DIPGRIND (5937474, r10 − 11874954)
landing both occur at j10 = 5937478, 5937479,
6148147). The eleventh descent is expected to be
again a **new cascade with different constants**,
not the tenth one repeated, so the bands remain
finite parses rather than a cycle induction in
the current vocabulary.

What remains is the strictly smaller residual core:

> **TAIL2_END11**: for every j ≥ 5937478 and β ≥ 2,
> the TOP10 state `HB [652285; 206767; 138671;
> 25145; 13306; 4643; 2871; 335; 235; 42; 19]
> 4042956 1 5937475 ((2 * j, 2) :: (1, 1) ::
> repeat (1, 2) (β − 1)) 1` reaches
> `HB pb A 1 (2 * β + 1) [] 1` for some pb, A
> with β ≤ A.

It is smaller than TAIL2_END10 on every axis: one
pair at one fixed TOP10 state (one full cycle below
the TOP9 state), and only the range j ≥ 8789331 in
TOP9 parameters — the whole range
2851854 ≤ j ≤ 8789330 is proved. The core's range
shrank from [2851854, ∞) to [8789331, ∞); the band
width roughly doubled again (2851854 → 8789330).
Stated plainly: **TAIL2_END10 does NOT fall outright
in Phase 56 — it is PROVED for
2851854 ≤ j ≤ 8789330 and reduced, above that, to
TAIL2_END11**: via **`TAIL2_END10_of56`** and
**`ESC_ERA_LAW_56`**, and Loop.v Part 4q's
**`ESC_ITER_BIG8_56` / `ESC_ITER_BIG8_56_step`**,
**H_LOOP's ESC side now rests on TAIL2_END11
alone**. The reduction chain CASCADE_LANDING →
CASCADE_STAGE4_BIG → CASCADE_STAGE4_TAIL →
TAIL2_BIG → TAIL2_END → TAIL2_END2 → TAIL2_END3 →
TAIL2_END4 → TAIL2_END5 → TAIL2_END6 → TAIL2_END7
→ TAIL2_END8 → TAIL2_END9 → TAIL2_END10 →
TAIL2_END11
is fully mechanised. No F-17: every Phase 56
closing/fence statement was machine-tested in
hsim56.py before mechanisation (the canonical
chain's slice-queue verification trail is the
one piece still completing, as recorded above).

**Mechanised (new file `rocq/Grind24.v`, 5133
lines; Loop.v 1849 lines).** `CASCADE56`,
`TOP56_TO_TOP10`, `TOP56_2`, `TOP56_4`, `TOP56_6`,
`TOP56_BAND`, the Definition `TAIL2_END11`,
`TAIL2_END10_of56`, `ESC_ERA_LAW_56`; Loop.v
Part 4q adds `ESC_ITER_BIG8_56` /
`ESC_ITER_BIG8_56_step`. Full clean rebuild of all
**thirty-nine** files passes (completed
2026-11-26 21:31 UTC in a fresh copy; a clean-copy
rebuild reproduced all thirty-nine
.vo byte sizes identically, after the working
tree's stale Std.vo — built against the pre-Phase
56 Loop.vo — was recompiled);
Grind24.v's own 8 audits and Loop.v's 53 audits
report "Closed under the global context"
(275 closed audits across all thirty-nine
build logs, no Axioms sections); no Admitted /
Axiom / Parameter in the 35,114 lines of .v
sources. The checkpointed phase10 background run
was not disturbed (read-only checks only; its
checkpoint/log timestamps remain 2026-11-24).

**Phase 56 fix-up note (conversion stack
overflows, fifth generation).** The Phase 52–55
lessons were applied from the start — CASCADE56
was split into twenty-three sub-lemmas
(CASCADE56a–w, ≤ 56 steps each; the five pop12
landings with max(A, s) ≳ 175000 isolated as
singleton sub-lemmas with the eqb/vm numeral
replaces), the numeral identities factored into
standalone lemmas `NUM56a`–`n` plus the
closed-multiplication identities `NUM56X1`–`X48`,
the three repeat-list identities factored as
`REP56a`–`c` with their S-form companions, the
five primitive constructors emitted as fully
explicit exact terms, closed side goals
discharged by `closearith`, and intermediate
configs stated in S-forms pre-emptively at every
site with atoms ≥ 100000 (the Phase 55 lesson).
One new threshold appeared, fixed without
changing any statement: S-form rewrite lemmas
(atom = S …) are only applicable for atoms
≥ 7426 — the `of_num_uint` abstract-large-number
threshold; below it the literal is already unary,
the rewrite leaves the goal identical and Coq
rejects the tactic, while the constructor pattern
unifies with the unary form directly (the one
affected site was the cascade-step-6 PX2A at
p = 1260, whose NUM56tb2 rewrite is simply
dropped). Harness-side: at this scale the harness
was restructured around lazy RLE waypoint
expansion — materialising one full expanded chain
is ~19 GB and OOM-killed the first hsim56 draft;
waypoints are stored run-length-encoded (799
entries) and expanded one config at a time — and
the slice walker checkpoints every 50,000 records
(a runtime sweep killed the first canonical-queue
cycle before its end-of-cycle checkpoint; the
periodic checkpoints make every later cycle
sweep-safe). The step scripts are otherwise
verbatim; every lemma statement is unchanged.

**Phase 57 (2026-11-27): the TOP10 state's eleventh
descent mechanised as a fixed parse; TAIL2_END11
proved for 5937478 ≤ j ≤ 17812434 and reduced to the
TOP11-state core TAIL2_END12.** Phase 56 left the
core TAIL2_END11 — the TOP10 totality at r10 = 2j,
j ≥ 5937478, where the GRIND11 pair (r10 − 6, 2) at
counter 5937474 exceeds the `CLEANG_even` floor
r10 ≤ 11874954 and the rounds take the DIPDESC boundary
an eleventh time. Phase 57 traces that eleventh descent
in the new harness `rocq/hsim57.py` (the classifier
first validated by exact reproduction of the
Phase 56 classified chain, 807 steps, 0 mismatches;
the classified chains at (5937478, 2) and
(5937478, 3) are 25 steps each to the era landing
and waypoint-identical modulo the β tail — the
parse is (j, β)-uniform; the TOP11 finals
asserted verbatim at eight (j11, β) points
including the band edge j11 = 11874957,
A = 23749914; the twelfth fence — the GRIND12
state and the DIPGRIND (11874954, r11′ − 23749914)
landing — asserted at j11 = 11874958 / 11874959 /
12500000; a primitive-step audit. The span-sliced
walk queues — `phase57-work/jobs/`, `jobs-front/`,
`jobs-junk/` — did NOT complete: the front queue's
walker crashed on its first job (walkslice57.py
called the Phase 56 function name `TOP9` for
`TOP10:` sources), canon-C01 and junk-C01 started
without recording a result, and no slice process
is running; the front segments at the four
non-canonical points are therefore not
walk-verified (the front at the canonical points
is covered by the classifier chains), and the
assembled evidence is in
`build-logs-57/hsim57-parts-summary.txt`. The
mechanisation below does not depend on those
queues: every CASCADE57 step statement was fixed
by the streaming classifier chains at β = 2 and
β = 3 before generation, and the file is
kernel-verified) and finds the eleventh descent is
again a **fixed parse, uniform in (j, β)** — a
short one again:

- **TOP57_TO_TOP11**: TOP10's front (TUP +
  `hGRIND_even` 2968735 + TUP2_1 + TDN + TUP) reaches
  GRIND11, and **DIPGRIND (5937474, 2(j − 5937477))**
  lands on the DIP11 spine `HC [4042956; 652285;
  206767; 138671; 25145; 13306; 4643; 2871; 335;
  235; 42; 19] 0 3 2
  ((1, 2)^5937474 ++ W)`,
  W = ((2(j − 5937477), 2) :: (1, 1) ::
  (1, 2)^(β − 1)).
- **CASCADE57** (a fixed parse of only 17 steps —
  the CASCADE55 pattern again, against CASCADE56's
  799; every frame and counter a literal; stated for an
  **arbitrary tail w**): 3 TUP, 2 TDN, 2 PX2A,
  2 pop12, 1 PUSH, 1 DIPGRIND (a single level
  (652283, 2738384)), 1 `hGRIND` 103381, 1 POP,
  1 `hGRIND_even` 755667, 1 TUP2_1,
  1 `CLEANG_even` 1369188, 1 TRANS2_1; the frame
  **shrinks** from eleven blocks to ten;
  landing at the **TOP11 state** `HB [1511339;
  790956; 25145; 13306; 4643; 2871; 335;
  235; 42; 19] 8675859 1 11874955 W`.
- **TOP11 closes by the size of r11′ = 2(j − 5937477)**:
  r11′ = 2 (**TOP57_2**: TRANS2_1 + CASCADE_POPFIN,
  A = 11874955 + β); r11′ = 4 (**TOP57_4**: TUP +
  `hGRIND_even` 5937475 + TRANS2_2 + CASCADE_POPFIN,
  A = β + 2); r11′ = 6 (**TOP57_6**: TUP +
  `hGRIND_even` 5937475 + TUP2_1 + TDN + TRANS2_1 +
  CASCADE_POPFIN, A = β + 4); and band 11,
  8 ≤ r11′ ≤ 23749914 (**TOP57_BAND**, r11′ = 2j11,
  4 ≤ j11 ≤ 11874957: TUP + `hGRIND_even` 5937475 +
  TUP2_1 + TDN + TUP onto
  `HC [8675859; 1511339; …] 11874954 3 2 ((r11′ − 6, 2) ::
  tail)`, whose pair grinds **cleanly** by
  CLEANG_even — the floor (r11′ − 8)/2 + 1 ≤ 11874954 is
  exactly r11′ ≤ 23749914 — then TRANS2_1 +
  CASCADE_POPFIN, A = r11′ + β − 2).

No harness-caught correction to any mechanised
statement this phase: the characterisation matched
the Phase 46–56 pattern. Two harness-side defects
were found and are recorded honestly: finals57.py
crashed after its eight finals (an undefined name
in its fence section; the fence was re-run
separately as fence57.py, all pass), and the slice
walker's TOP9/TOP10 name slip left the walk queues
unfinished (above).

For r11′ ≥ 23749916 (j11 ≥ 11874958, i.e.
TOP10-parameter j ≥ 17812435) the pair (r11′ − 6, 2)
at counter 11874954 exceeds the CLEANG_even floor
and the rounds take the DIPDESC boundary a
**twelfth** time (hsim57 fence: the GRIND12
state and the DIPGRIND (11874954, r11′ − 23749914)
landing both occur at j11 = 11874958, 11874959,
12500000). The twelfth descent is expected to be
again a **new cascade with different constants**,
not the eleventh one repeated, so the bands remain
finite parses rather than a cycle induction in
the current vocabulary.

What remains is the strictly smaller residual core:

> **TAIL2_END12**: for every j ≥ 11874958 and β ≥ 2,
> the TOP11 state `HB [1511339; 790956; 25145;
> 13306; 4643; 2871; 335; 235; 42; 19]
> 8675859 1 11874955 ((2 * j, 2) :: (1, 1) ::
> repeat (1, 2) (β − 1)) 1` reaches
> `HB pb A 1 (2 * β + 1) [] 1` for some pb, A
> with β ≤ A.

It is smaller than TAIL2_END11 on every axis: one
pair at one fixed TOP11 state (one full cycle below
the TOP10 state), and only the range j ≥ 17812435 in
TOP10 parameters — the whole range
5937478 ≤ j ≤ 17812434 is proved. The core's range
shrank from [5937478, ∞) to [17812435, ∞); the band
width roughly doubled again (5937478 → 17812434).
Stated plainly: **TAIL2_END11 does NOT fall outright
in Phase 57 — it is PROVED for
5937478 ≤ j ≤ 17812434 and reduced, above that, to
TAIL2_END12**: via **`TAIL2_END11_of57`** and
**`ESC_ERA_LAW_57`**, and Loop.v Part 4r's
**`ESC_ITER_BIG8_57` / `ESC_ITER_BIG8_57_step`**,
**H_LOOP's ESC side now rests on TAIL2_END12
alone**. The reduction chain CASCADE_LANDING →
CASCADE_STAGE4_BIG → CASCADE_STAGE4_TAIL →
TAIL2_BIG → TAIL2_END → TAIL2_END2 → TAIL2_END3 →
TAIL2_END4 → TAIL2_END5 → TAIL2_END6 → TAIL2_END7
→ TAIL2_END8 → TAIL2_END9 → TAIL2_END10 →
TAIL2_END11 → TAIL2_END12
is fully mechanised. No F-18: every Phase 57
closing/fence statement was machine-tested in
hsim57.py before mechanisation (the canonical
chain's slice-queue verification trail is the
one piece left unfinished, as recorded above).

**Mechanised (new file `rocq/Grind25.v`, 691
lines; Loop.v 1916 lines).** `CASCADE57`,
`TOP57_TO_TOP11`, `TOP57_2`, `TOP57_4`, `TOP57_6`,
`TOP57_BAND`, the Definition `TAIL2_END12`,
`TAIL2_END11_of57`, `ESC_ERA_LAW_57`; Loop.v
Part 4r adds `ESC_ITER_BIG8_57` /
`ESC_ITER_BIG8_57_step`. Full clean rebuild of all
**forty** files passes (completed
2026-11-26 23:40 UTC in a fresh copy; a clean-copy
rebuild reproduced all forty
.vo byte sizes identically, after the working
tree's stale Std.vo — built against the pre-Phase
57 Loop.vo — was recompiled);
Grind25.v's own 8 audits and Loop.v's 55 audits
report "Closed under the global context"
(285 closed audits across all forty
build logs, no Axioms sections); no Admitted /
Axiom / Parameter in the 35,872 lines of .v
sources. The checkpointed phase10 background run
was not disturbed (read-only checks only; its
checkpoint/log timestamps remain 2026-11-24).

**Phase 57 fix-up note.** The Phase 52–56
lessons were applied from the start — CASCADE57
was split into four sub-lemmas
(CASCADE57a steps 1–8, CASCADE57b step 9,
CASCADE57c steps 10–16, CASCADE57d step 17), the
numeral identities factored into standalone
lemmas `NUM57a`–`p` (the closings/split subset)
plus the closed-arithmetic identities
`NUM57X1`–`X18`, the three repeat-list identities
factored as `REP57a`–`c` with their S-form
companions, the PX2A primitive constructors
emitted as fully explicit exact terms, closed
side goals discharged by `closearith`, and the
TOP11 front reusing Grind24.v's `NUM56h` /
`NUM56a` / `NUM56b` / `NUM56i` verbatim (same
constants). No conversion stack overflow occurred
at this scale; the step scripts are otherwise
verbatim and every lemma statement is unchanged.

**Phase 58 (2026-11-27): the TOP11 state's twelfth
descent mechanised as a fixed parse; TAIL2_END12
proved for 11874958 ≤ j ≤ 41278052 and reduced to
the TOP12-state core TAIL2_END13.** Phase 57 left
the core TAIL2_END12 — the TOP11 totality at
r11 = 2j, j ≥ 11874958, where the GRIND12 pair
(r11 − 6, 2) at counter 11874954 exceeds the
`CLEANG_even` floor r11 ≤ 23749914 and the rounds
take the DIPDESC boundary a twelfth time. Phase 58
traces that twelfth descent in the new harness
`rocq/hsim58.py` (the classifier first validated
by exact reproduction of the Phase 57 classified
chain, 25 steps, 0 mismatches; the classified
chains at (11874958, 2) and (11874958, 3) are 498
steps each to the era landing and
waypoint-identical modulo the β tail over all 490
cascade steps — the parse is (j, β)-uniform; the
TOP12 finals asserted verbatim at eight (j12, β)
points including the band edge j12 = 29403095,
A = 58806190; the thirteenth fence — the GRIND13
state and the DIPGRIND (29403092, r12′ − 58806190)
landing — asserted at j12 = 29403096 / 29403097 /
30000000; a primitive-step audit. The span-sliced
walk queues — `phase58-work/jobs/`, `jobs-front/`,
`jobs-junk/` (46 jobs) — did NOT complete:
canon-C01's first run was stopped for compiles
before its first 50,000-record checkpoint (its
records carry the ~11.87M-pair DIP12 spine) and
its progress was lost; front-1 matched 5/6 front
waypoints and checkpointed inside the DIP12
descent (resumable; the driver now resumes from
an existing checkpoint); the queues were
relaunched after the rebuild, canon-C01 running
at the time of writing; the front at the four
non-canonical points is therefore walk-verified
only up to the DIP12 descent entry (the front at
the canonical points is covered by the classifier
chains), and the assembled evidence is in
`build-logs-58/hsim58-parts-summary.txt`. The
mechanisation below does not depend on those
queues: every CASCADE58 step statement was fixed
by the streaming classifier chains at β = 2 and
β = 3 before generation, and the files are
kernel-verified) and finds the twelfth descent is
again a **fixed parse, uniform in (j, β)** — a
**long** one again (the CASCADE56 pattern, against
CASCADE57's 17 steps):

- **TOP58_TO_TOP12**: TOP11's front (TUP +
  `hGRIND_even` 5937475 + TUP2_1 + TDN + TUP)
  reaches GRIND12, and **DIPGRIND (11874954,
  2(j − 11874957))** lands on the DIP12 spine
  `HC [8675859; 1511339; 790956; 25145; 13306;
  4643; 2871; 335; 235; 42; 19] 0 3 2
  ((1, 2)^11874954 ++ W)`,
  W = ((2(j − 11874957), 2) :: (1, 1) ::
  (1, 2)^(β − 1)).
- **CASCADE58** (a fixed parse of **490 steps**;
  every frame and counter a literal; stated for an
  **arbitrary tail w**): 110 TUP, 71 TDN, 68 pop12,
  47 DIPGRIND, 37 TUP2_1, 31 `hGRIND_even`, 28 PUSH,
  20 PX2A, 20 POP, 10 CLEANG_odd, 10 TRANS2_1,
  10 PUSHX, 8 CLEANG_even, 7 PX2Bgen, 6 PX2B0,
  5 PX2A0, 2 TRANS2_2; the frame **grows** from
  ten blocks to eleven; landing at the **TOP12
  state** `HB [1523948; 426279; 308525; 58213;
  30332; 931; 608; 77; 35; 20; 0] 14897638 1
  29403093 W`.
- **TOP12 closes by the size of r12′ = 2(j −
  11874957)**: r12′ = 2 (**TOP58_2**: TRANS2_1 +
  CASCADE_POPFIN, A = 29403093 + β); r12′ = 4
  (**TOP58_4**: TUP + `hGRIND_even` 14701544 +
  TRANS2_2 + CASCADE_POPFIN, A = β + 2); r12′ = 6
  (**TOP58_6**: TUP + `hGRIND_even` 14701544 +
  TUP2_1 + TDN + TRANS2_1 + CASCADE_POPFIN,
  A = β + 4); and band 12, 8 ≤ r12′ ≤ 58806190
  (**TOP58_BAND**, r12′ = 2j12, 4 ≤ j12 ≤ 29403095:
  TUP + `hGRIND_even` 14701544 + TUP2_1 + TDN + TUP
  onto GRIND13, then `CLEANG_even` at counter
  29403092 — the floor (r12′ − 8)/2 + 1 ≤ 29403092
  is exactly r12′ ≤ 58806190 — then TRANS2_1 +
  CASCADE_POPFIN, A = r12′ + β − 2).
- **The thirteenth fence**: at r12′ ≥ 58806192
  (j12 ≥ 29403096; TOP11 parameter j ≥ 41278053)
  the pair (r12′ − 6, 2) at counter 29403092 again
  exceeds the floor and the rounds take the
  DIPDESC boundary a thirteenth time; hsim58.py
  asserts the GRIND13 state and the thirteenth
  DIPGRIND landing there. The thirteenth descent
  is again expected to be a new cascade with
  different constants — the bands remain finite
  parses, not a cycle induction (the Phase 38
  strategic verdict, holding).

It is smaller than TAIL2_END12 on every axis: one
pair at one fixed TOP12 state (one full cycle below
the TOP11 state), and only the range j ≥ 41278053 in
TOP11 parameters — the whole range
11874958 ≤ j ≤ 41278052 is proved. The core's range
shrank from [11874958, ∞) to [41278053, ∞); the band
width roughly doubled again (11874958 → 41278052).
Stated plainly: **TAIL2_END12 does NOT fall outright
in Phase 58 — it is PROVED for
11874958 ≤ j ≤ 41278052 and reduced, above that, to
TAIL2_END13**: via **`TAIL2_END12_of58`** and
**`ESC_ERA_LAW_58`**, and Loop.v Part 4s's
**`ESC_ITER_BIG8_58` / `ESC_ITER_BIG8_58_step`**,
**H_LOOP's ESC side now rests on TAIL2_END13
alone**. The reduction chain CASCADE_LANDING →
CASCADE_STAGE4_BIG → CASCADE_STAGE4_TAIL →
TAIL2_BIG → TAIL2_END → TAIL2_END2 → TAIL2_END3 →
TAIL2_END4 → TAIL2_END5 → TAIL2_END6 → TAIL2_END7
→ TAIL2_END8 → TAIL2_END9 → TAIL2_END10 →
TAIL2_END11 → TAIL2_END12 → TAIL2_END13
is fully mechanised. No F-18: every Phase 58
closing/fence statement was machine-tested in
hsim58.py before mechanisation (the canonical
chain's slice-queue verification trail is the
one piece left unfinished, as recorded above).

**Mechanised (new files `rocq/Grind26.v`, 2227
lines, `rocq/Grind26a.v`, 26 lines,
`rocq/Grind26b.v`, 918 lines, `rocq/Grind26c.v`,
111 lines, `rocq/Grind26d.v`, 43 lines,
`rocq/Grind26e.v`, 57 lines, `rocq/Grind26f.v`,
70 lines, `rocq/Grind26g.v`, 186 lines; Loop.v
1984 lines).** `CASCADE58` (as the composition
of the eighteen consecutive sub-lemmas
`CASCADE58a`–`r`), `TOP58_TO_TOP12`, `TOP58_2`,
`TOP58_4`, `TOP58_6`, `TOP58_BAND`, the
Definition `TAIL2_END13`, `TAIL2_END12_of58`,
`ESC_ERA_LAW_58`; Loop.v Part 4s adds
`ESC_ITER_BIG8_58` / `ESC_ITER_BIG8_58_step`.
Full clean rebuild of all **forty-eight** files
passes (fresh copy `rebuild58/`; every file
compiled untuned, no tuned retry needed; all
forty-eight .vo byte sizes identical to the
working tree); the Phase 58 files' own 8 audits
and Loop.v's 57 audits report "Closed under the
global context" (295 closed audits across all
forty-eight build logs, no Axioms sections); no
Admitted / Axiom / Parameter in the 39,578 lines
of .v sources. The checkpointed phase10
background run was not disturbed (read-only
checks only; its checkpoint/log timestamps
remain 2026-11-24), and neither were the Phase 56
slice queues.

**Phase 58 fix-up note.** The Phase 52–57 lessons
were applied from the start — CASCADE58 split
into eighteen sub-lemmas, the numeral identities
factored into `NUM58a`–`p` / `NUM58X1`–`X48`, the
repeat-list identities as `REP58a`–`c`, the
primitive constructors as fully explicit exact
terms, closed side goals through `closearith`,
and the TOP12 front reusing Grind25.v's
`NUM57h` / `NUM57a` / `NUM57b` / `NUM57i`
verbatim. Three NEW memory findings at the
29.4M-atom scale, all fix-ups with no statement
affected: (1) **the `lia` bomb** — `closearith`'s
`lia` branch on the `hGRIND_even` side goals
`1 <= 14701544` and `14701544 <= 14897637`
consumed over 5.9 GB and OOM-killed three
compiles (bisected: the grind block alone peaked
5,943 MB); the side goals are now discharged by
the VM-proved leb lemmas `S58g1` / `S58g2`
(Grind26a.v), and the block compiles in 8 s at
~1.5 GB (TOP58_4 / TOP58_6 in 2 s each). At
~10⁷-atom scale, `lia` must never see a goal
mentioning the atoms. (2) **`vm_compute` under GC
tuning thrashes** — CASCADE58r's two closed
identities at 29.4M stalled over 20 minutes under
`OCAMLRUNPARAM=space_overhead=40` (and kernel
`reflexivity` on them OOM-kills: conversion
materialises the unary chains); they were
factored into Grind26a.v (`S58r1` / `S58r2`, with
the front identities `S58f1`–`f3`), compiled
standalone by `eqb`/`vm_compute` in a fresh
process in 22–42 s, and the r-block was patched
post-generation to `rewrite S58r1` / `rewrite
S58r2`. Big closed identities belong in a tiny
early file. (3) **per-lemma file splits reset
the conversion-garbage ratchet** — the bare
import baseline is only ~445 MB, but
TOP58_TO_TOP12 alone peaks 4,214 MB (the 11.87M
DIPGRIND spine) and the combined tail file
OOM-killed at ~5,955 MB although every lemma
fits individually; hence the closings live one
per file (Grind26c–g). A related data point: the
direct-apply variant of the grind block (no
NUM58a rewrite) fails with a clean kernel
**Stack overflow** — the (2t + 4) ≡ 29403092
conversion recurses 29.4M deep on the default
8 MB stack — so the rewrite path remains
mandatory. The single-file draft of the phase
(Grind26.v at 3,438 lines) and the two-file split
both proved un-compilable on this host; the
eight-file split is operational only.

**Phase 59 (2026-11-27): the TOP12 state's thirteenth
descent mechanised as a fixed parse; TAIL2_END13
proved for 29403096 ≤ j ≤ 88209288 and reduced to
the TOP13-state core TAIL2_END14.** Phase 58 left
the core TAIL2_END13 — the TOP12 totality at
r12 = 2j, j ≥ 29403096, where the GRIND13 pair
(r12 − 6, 2) at counter 29403092 exceeds the
`CLEANG_even` floor r12 ≤ 58806190 and the rounds
take the DIPDESC boundary a thirteenth time. Phase 59
traces that thirteenth descent in the new harness
`rocq/hsim59.py` (the classifier first validated
by exact reproduction of the Phase 58 classified
chain, 498 steps, 0 mismatches; the classified
chains at (29403096, 2) and (29403096, 3) are 594
steps each to the era landing and identical
modulo the β tail over steps 1..592 (the front
plus all 586 cascade steps; the two closing steps
are β-dependent by design) — the parse is
(j, β)-uniform; the
TOP13 finals asserted verbatim at eight (j13, β)
points including the band edge j13 = 58806193,
A = 117612386; the fourteenth fence — the GRIND14
state and the DIPGRIND (58806190, r13′ − 117612386)
landing — asserted at j13 = 58806194 / 58806195 /
60000000; a primitive-step audit. NO span-sliced
walk queues were built this phase (the Phase
56/57/58 queues' remainders are still open; two
service restarts on 2026-11-27 interrupted the
β = 3 chain run three times in all — it was
completed by a resume variant of the chain driver
— and killed the first finals59 run after the
finals and one fence, which was re-run to a full
pass; the front at the canonical points is
covered by the classifier chains, and the
assembled evidence is in
`build-logs-59/hsim59-parts-summary.txt`. The
mechanisation below does not depend on those
queues: every CASCADE59 step statement was fixed
by the streaming classifier chains at β = 2 and
β = 3 before generation, and the files are
kernel-verified) and finds the thirteenth descent is
again a **fixed parse, uniform in (j, β)** — a
**long** one again (the CASCADE56/58 pattern):

- **TOP59_TO_TOP13**: TOP12's front (TUP +
  `hGRIND_even` 14701544 + TUP2_1 + TDN + TUP)
  reaches GRIND13, and **DIPGRIND (29403092,
  2(j − 29403095))** lands on the DIP13 spine
  `HC [14897638; 1523948; 426279; 308525; 58213;
  30332; 931; 608; 77; 35; 20; 0] 0 3 2
  ((1, 2)^29403092 ++ W)`,
  W = ((2(j − 29403095), 2) :: (1, 1) ::
  (1, 2)^(β − 1)).
- **CASCADE59** (a fixed parse of **586 steps**;
  every frame and counter a literal; stated for an
  **arbitrary tail w**): 131 TUP, 84 TDN, 72 pop12,
  56 DIPGRIND, 46 TUP2_1, 39 `hGRIND_even`, 33 PUSH,
  30 PX2A, 20 POP, 19 TRANS2_1, 15 CLEANG_even,
  11 PUSHX, 8 CLEANG_odd, 6 PX2B0, 6 PX2Bgen,
  5 `hGRIND`, 4 PX2A0, 1 TRANS2_2; the frame is
  **replaced, not grown** — eleven blocks become
  nine (the first non-growing transition of the
  TOP sequence); landing at the **TOP13 state**
  `HB [7965811; 4012920; 308090; 49409; 7710; 1059;
  199; 101; 0] 34304475 1 58806191 W`.
- **TOP13 closes by the size of r13′ = 2(j −
  29403095)**: r13′ = 2 (**TOP59_2**: TRANS2_1 +
  CASCADE_POPFIN, A = 58806191 + β); r13′ = 4
  (**TOP59_4**: TUP + `hGRIND_even` 29403093 +
  TRANS2_2 + CASCADE_POPFIN, A = β + 2); r13′ = 6
  (**TOP59_6**: TUP + `hGRIND_even` 29403093 +
  TUP2_1 + TDN + TRANS2_1 + CASCADE_POPFIN,
  A = β + 4); and band 13, 8 ≤ r13′ ≤ 117612386
  (**TOP59_BAND**, r13′ = 2j13, 4 ≤ j13 ≤ 58806193:
  TUP + `hGRIND_even` 29403093 + TUP2_1 + TDN + TUP
  onto GRIND14, then `CLEANG_even` at counter
  58806190 — the floor (r13′ − 8)/2 + 1 ≤ 58806190
  is exactly r13′ ≤ 117612386 — then TRANS2_1 +
  CASCADE_POPFIN, A = r13′ + β − 2).
- **The fourteenth fence**: at r13′ ≥ 117612388
  (j13 ≥ 58806194; TOP12 parameter j ≥ 88209289)
  the pair (r13′ − 6, 2) at counter 58806190 again
  exceeds the floor and the rounds take the
  DIPDESC boundary a fourteenth time; hsim59.py
  asserts the GRIND14 state and the fourteenth
  DIPGRIND landing there. The fourteenth descent
  is again expected to be a new cascade with
  different constants — the bands remain finite
  parses, not a cycle induction (the Phase 38
  strategic verdict, holding).

It is smaller than TAIL2_END13 on every axis: one
pair at one fixed TOP13 state (one full cycle below
the TOP12 state), and only the range j ≥ 88209289 in
TOP12 parameters — the whole range
29403096 ≤ j ≤ 88209288 is proved. The core's range
shrank from [29403096, ∞) to [88209289, ∞); the band
width roughly doubled again (29403095 → 88209288).
Stated plainly: **TAIL2_END13 does NOT fall outright
in Phase 59 — it is PROVED for
29403096 ≤ j ≤ 88209288 and reduced, above that, to
TAIL2_END14**: via **`TAIL2_END13_of59`** and
**`ESC_ERA_LAW_59`**, and Loop.v Part 4t's
**`ESC_ITER_BIG8_59` / `ESC_ITER_BIG8_59_step`**,
**H_LOOP's ESC side now rests on TAIL2_END14
alone**. The reduction chain CASCADE_LANDING →
CASCADE_STAGE4_BIG → CASCADE_STAGE4_TAIL →
TAIL2_BIG → TAIL2_END → TAIL2_END2 → TAIL2_END3 →
TAIL2_END4 → TAIL2_END5 → TAIL2_END6 → TAIL2_END7
→ TAIL2_END8 → TAIL2_END9 → TAIL2_END10 →
TAIL2_END11 → TAIL2_END12 → TAIL2_END13 →
TAIL2_END14
is fully mechanised. No F-19: every Phase 59
closing/fence statement was machine-tested in
hsim59.py before mechanisation.

**Mechanised (new files `rocq/Grind27.v`, 2466
lines, `rocq/Grind27a.v`, 32 lines,
`rocq/Grind27h.v`, 25 lines, `rocq/Grind27i.v`,
18 lines, `rocq/Grind27j.v`, 26 lines,
`rocq/Grind27k.v`, 14 lines, `rocq/Grind27l.v`,
12 lines, `rocq/Grind27m.v`, 13 lines,
`rocq/Grind27n.v`, 12 lines, `rocq/Grind27o.v`,
22 lines, `rocq/Grind27b.v`, 1266 lines,
`rocq/Grind27c.v`, 117 lines, `rocq/Grind27d.v`,
45 lines, `rocq/Grind27e.v`, 61 lines,
`rocq/Grind27f.v`, 74 lines, `rocq/Grind27g.v`,
189 lines; Loop.v 2054 lines).** `CASCADE59` (as
the composition of the twenty-one consecutive
sub-lemmas `CASCADE59a`–`u`), `TOP59_TO_TOP13`,
`TOP59_2`, `TOP59_4`, `TOP59_6`, `TOP59_BAND`, the
Definition `TAIL2_END14`, `TAIL2_END13_of59`,
`ESC_ERA_LAW_59`; Loop.v Part 4t adds
`ESC_ITER_BIG8_59` / `ESC_ITER_BIG8_59_step`.
Full clean rebuild of all **sixty-four** files
passes (fresh copy `rebuild59/`; every file's
accepted build is untuned; all sixty-four .vo
byte sizes identical to the working tree); the Phase 59 files' own 8 audits
and Loop.v's 59 audits report "Closed under the
global context" (305 closed audits across
all sixty-four build logs, no Axioms sections); no
Admitted / Axiom / Parameter in the 44,040 lines
of .v sources. The checkpointed phase10
background run was not disturbed (read-only
checks only; its checkpoint/log timestamps
remain 2026-11-24), and neither were the Phase 56
slice queues; the Phase 58 queues were killed by
both 2026-11-27 service restarts and relaunched
exactly as before each time, and were stopped
once more by hand for the remainder of the clean
rebuild — Grind25 OOM-killed twice under queue
contention (peak ~5,125 MB solo) and its GC-tuned
retry thrashed in the NUM57 vm_compute block;
with the queues stopped it compiled untuned, as
did Grind26 (spine spike ~4,961 MB solo) — and
relaunched after the rebuild completed (driver
log `phase58-work/queues-driver.log`; the
queues' checkpoints persist on disk, the same
stop-for-compiles pattern Phase 58 itself used).

**Phase 59 fix-up note.** The Phase 52–58 lessons
were applied from the start — CASCADE59 split
into twenty-one sub-lemmas, the numeral identities
factored into `NUM59X1`–`X70`, the repeat-list
identities as `REP59a`–`d`, the primitive
constructors as fully explicit exact terms, closed
side goals through VM-proved leb lemmas
(`S59g0` / `S59g1` / `S59g2` / `S59h0` / `S59a1`),
and the TOP13 front reusing Grind26.v's
`NUM58h` / `NUM58a` / `NUM58b` / `NUM58i` and
Grind26a.v's `S58g1` / `S58g2` verbatim. Four NEW
findings at the 58.8M-atom scale, all fix-ups with
no statement affected: (1) **`Nat.add` is not
tail-recursive in the VM, so add/mul identities
at 58.8M are unprovable by direct evaluation** —
`58806190 = 2 * 29403093 + 4` by `eqb`/`vm_compute`
peaks ~5.0–5.6 GB and is OOM-killed (three
attempts, including a specialised `hGRIND_even`
corollary by direct apply and a `leb` variant —
the VM evaluates the add argument fully before
either runs); the working proof **splits the
addend and reshapes symbolically**: split
`29403093 = 14701546 + 14701547` (eqb/vm), rewrite
by the generic ring identity
`2 * (a + b) + 4 = a + (b + (a + (b + 4)))` over
variables, then eqb/vm on the right-associated sum
whose add recursions are all ≤ 14701547 deep
(`NUM59a`, Grind27j.v, peak 4,071 MB; the same
pattern proves `S59ru2`, Grind27o.v). A
`replace … by (eqb/vm)` whose side goal still
contains the unsplit `2 * (a + b)` does NOT work —
the reshaping must be the generic ring identity.
Relatedly, several 58.8M identities in ONE process
accumulate past the ceiling (four in one file
OOM'd at 5,468 MB): **at most two 58.8M-scale
identities per companion file** (two-per-file
files peak ~3.56 GB). Also recorded:
`native_compute` is **disabled at configure time**
in this toolchain (the warning falls back to
`vm_compute`) — no native shortcut exists.
(2) **Kernel conversion on ~10⁵ atoms is
value-dependent** — `S 308089 = 308090` by
`reflexivity` stack-overflows while
`S 308524 = 308525` converts fine (both ~3·10⁵;
isolated probes). Two generator branches carried
latent instances: gen58's plain `hGRIND` branch
emitted no `arith_rewrite` at all (CASCADE58 had
no plain `hGRIND` steps, so the branch was never
exercised; CASCADE59's step 7, `hGRIND 213137`,
overflowed until both (2t + 3) and (2t + 6) were
factored), and its `hGRIND_even` branch factored
(2t + 4) but left the source counter's `(S a2)`
conversion to the apply (CASCADE58's a2 values
happened to convert; CASCADE59's step 571 drew
a2 = 308089 and overflowed). Both branches now
factor every arithmetic form at scale — the
standing rule strengthens: **never let any
arithmetic form of a lemma meet a big goal atom
without a preceding factored rewrite, at any
scale ≥ ~10⁵, because convertibility is not
predictable from size alone**. (3) **GC tuning
thrash reconfirmed at 58.8M**: under
`OCAMLRUNPARAM=space_overhead=40` a single
`vm_compute` identity pins the heap at ~2.0 GB
and burns 300+ s CPU without finishing — the
identity files must compile untuned. (4) The
Phase 58 eight-file tail split generalises to a
**sixteen-file** Phase 59 layout (nine tiny
companion files Grind27a/h–o for the factored
facts, the cascade in Grind27.v + Grind27b.v,
the closings one per file Grind27c–g); with the
factored forms everywhere, the tail files compile
in seconds at ~450 MB and only the two cascade
files are heavy (peaks 3,091 / 3,608 MB).

**Phase 60 (2026-11-27): the TOP13 state's fourteenth
descent mechanised as a fixed parse; TAIL2_END14
proved for 58806194 ≤ j ≤ 194791432 and reduced to
the TOP14-state core TAIL2_END15.** Phase 59 left
the core TAIL2_END14 — the TOP13 totality at
r13 = 2j, j ≥ 58806194, where the GRIND14 pair
(r13 − 6, 2) at counter 58806190 exceeds the
`CLEANG_even` floor r13 ≤ 117612386 and the rounds
take the DIPDESC boundary a fourteenth time. Phase 60
traces that fourteenth descent in the new harness
`rocq/hsim60.py` (the classifier first validated
by exact reproduction of the Phase 59 classified
chain, 594 steps, 0 mismatches; the classified
chains at (58806194, 2) and (58806194, 3) are 671
steps each to the era landing and identical
modulo the β tail over steps 1..669 (the front
plus all 663 cascade steps; the two closing steps
are β-dependent by design) — the parse is
(j, β)-uniform; the
TOP14 finals asserted verbatim at eight (j14, β)
points including the band edge j14 = 135985239,
A = 271970478; the fifteenth fence — the GRIND15
state and the DIPGRIND (135985236, r14′ − 271970478)
landing — asserted at j14 = 135985240 / 135985241 /
200000000; a primitive-step audit. NO span-sliced
walk queues were built this phase (the Phase
56/57/58 queues' remainders are still open; a
service restart interrupted the β = 3 chain run
at step 281 — it was completed by a resume variant
of the chain driver; the front at the canonical points is
covered by the classifier chains, and the
assembled evidence is in
`build-logs-60/hsim60-parts-summary.txt`. The
mechanisation below does not depend on those
queues: every CASCADE60 step statement was fixed
by the streaming classifier chains at β = 2 and
β = 3 before generation, and the files are
kernel-verified) and finds the fourteenth descent is
again a **fixed parse, uniform in (j, β)** — a
**long** one again (the CASCADE56/58/59 pattern):

- **TOP60_TO_TOP14**: TOP13's front (TUP +
  `hGRIND_even` 29403093 + TUP2_1 + TDN + TUP —
  the Phase 59 front verbatim, reusing Grind27l's
  `NUM59h`, Grind27j's `NUM59a`, Grind27h's
  `NUM59b` / `NUM59i` and `S59g1` / `S59g2` /
  `S59h0`) reaches GRIND14, and **DIPGRIND (58806190,
  2(j − 58806193))** lands on the DIP14 spine
  `HC [34304475; 7965811; 4012920; 308090; 49409;
  7710; 1059; 199; 101; 0] 0 3 2
  ((1, 2)^58806190 ++ W)`,
  W = ((2(j − 58806193), 2) :: (1, 1) ::
  (1, 2)^(β − 1)).
- **CASCADE60** (a fixed parse of **663 steps**;
  every frame and counter a literal; stated for an
  **arbitrary tail w**): 148 TUP, 97 TDN, 92 pop12,
  66 DIPGRIND, 52 TUP2_1, 39 `hGRIND_even`, 38 PUSH,
  26 PX2A, 26 POP, 17 PUSHX, 14 CLEANG_odd,
  14 TRANS2_1, 10 PX2B0, 9 PX2Bgen, 9 CLEANG_even,
  5 PX2A0, 1 `hGRIND`; the frame is **neither grown
  nor shrunk** — nine blocks become nine (the
  second consecutive non-growing transition of the
  TOP sequence, after Phase 59's 11 → 9); landing at the **TOP14 state**
  `HB [10126538; 1236011; 698173; 177445; 95640;
  10129; 1243; 207; 19] 74737818 1 135985237 W`.
- **TOP14 closes by the size of r14′ = 2(j −
  58806193)**: r14′ = 2 (**TOP60_2**: TRANS2_1 +
  CASCADE_POPFIN, A = 135985237 + β); r14′ = 4
  (**TOP60_4**: TUP + `hGRIND_even` 67992616 +
  TRANS2_2 + CASCADE_POPFIN, A = β + 2); r14′ = 6
  (**TOP60_6**: TUP + `hGRIND_even` 67992616 +
  TUP2_1 + TDN + TRANS2_1 + CASCADE_POPFIN,
  A = β + 4); and band 14, 8 ≤ r14′ ≤ 271970478
  (**TOP60_BAND**, r14′ = 2j14, 4 ≤ j14 ≤ 135985239:
  TUP + `hGRIND_even` 67992616 + TUP2_1 + TDN + TUP
  onto GRIND15, then `CLEANG_even` at counter
  135985236 — the floor (r14′ − 8)/2 + 1 ≤ 135985236
  is exactly r14′ ≤ 271970478 — then TRANS2_1 +
  CASCADE_POPFIN, A = r14′ + β − 2).
- **The fifteenth fence**: at r14′ ≥ 271970480
  (j14 ≥ 135985240; TOP13 parameter j ≥ 194791433)
  the pair (r14′ − 6, 2) at counter 135985236 again
  exceeds the floor and the rounds take the
  DIPDESC boundary a fifteenth time; hsim60.py
  asserts the GRIND15 state and the fifteenth
  DIPGRIND landing there. The fifteenth descent
  is again expected to be a new cascade with
  different constants — the bands remain finite
  parses, not a cycle induction (the Phase 38
  strategic verdict, holding).

It is smaller than TAIL2_END14 on every axis: one
pair at one fixed TOP14 state (one full cycle below
the TOP13 state), and only the range j ≥ 194791433 in
TOP13 parameters — the whole range
58806194 ≤ j ≤ 194791432 is proved. The core's range
shrank from [58806194, ∞) to [194791433, ∞); the band
width grew again (58806193 → 194791432).
Stated plainly: **TAIL2_END14 does NOT fall outright
in Phase 60 — it is PROVED for
58806194 ≤ j ≤ 194791432 and reduced, above that, to
TAIL2_END15**: via **`TAIL2_END14_of60`** and
**`ESC_ERA_LAW_60`**, and Loop.v Part 4u's
**`ESC_ITER_BIG8_60` / `ESC_ITER_BIG8_60_step`**,
**H_LOOP's ESC side now rests on TAIL2_END15
alone**. The reduction chain CASCADE_LANDING →
CASCADE_STAGE4_BIG → CASCADE_STAGE4_TAIL →
TAIL2_BIG → TAIL2_END → TAIL2_END2 → TAIL2_END3 →
TAIL2_END4 → TAIL2_END5 → TAIL2_END6 → TAIL2_END7
→ TAIL2_END8 → TAIL2_END9 → TAIL2_END10 →
TAIL2_END11 → TAIL2_END12 → TAIL2_END13 →
TAIL2_END14 → TAIL2_END15
is fully mechanised. No F-19: every Phase 60
closing/fence statement was machine-tested in
hsim60.py before mechanisation.

**Mechanised (new files `rocq/Grind28.v`, 1667
lines, `rocq/Grind28ag.v`, 234 lines,
`rocq/Grind28ah.v`, 1161 lines, `rocq/Grind28j.v`,
1010 lines, `rocq/Grind28ai.v`, 46 lines,
`rocq/Grind28ak.v`, 71 lines, `rocq/Grind28al.v`,
68 lines, `rocq/Grind28aj.v`, 130 lines, and the
thirty-two tiny companion files `rocq/Grind28a.v`,
33 lines, `rocq/Grind28b.v`, 17 lines,
`rocq/Grind28c.v`, 27 lines, `rocq/Grind28d.v`,
12 lines, `rocq/Grind28e.v`, 12 lines,
`rocq/Grind28f.v`, 12 lines, `rocq/Grind28g.v`,
12 lines, `rocq/Grind28h.v`, 20 lines,
`rocq/Grind28i.v`, 14 lines, `rocq/Grind28k.v`,
19 lines, `rocq/Grind28q.v`, 24 lines,
`rocq/Grind28r.v`, 13 lines, `rocq/Grind28s.v`,
17 lines, `rocq/Grind28t.v`, 11 lines,
`rocq/Grind28u.v`, 11 lines, `rocq/Grind28v.v`,
12 lines, `rocq/Grind28w.v`, 19 lines,
`rocq/Grind28x.v`, 19 lines, `rocq/Grind28y.v`,
20 lines, `rocq/Grind28z.v`, 20 lines,
`rocq/Grind28aa.v`, 20 lines, `rocq/Grind28ab.v`,
41 lines, `rocq/Grind28ac.v`, 39 lines,
`rocq/Grind28ad.v`, 11 lines, `rocq/Grind28ae.v`,
9 lines, `rocq/Grind28af.v`, 9 lines,
`rocq/Grind28am.v`, 13 lines; the closings one per
file `rocq/Grind28l.v`, 114 lines,
`rocq/Grind28m.v`, 44 lines, `rocq/Grind28n.v`,
61 lines, `rocq/Grind28o.v`, 75 lines,
`rocq/Grind28p.v`, 196 lines; Loop.v 2131 lines).**
`CASCADE60` (as the composition of the twenty-two
consecutive sub-lemmas `CASCADE60a`–`v`, with
segment s split as `CASCADE60s1` / `CASCADE60s2`),
`TOP60_TO_TOP14`, `TOP60_2`, `TOP60_4`, `TOP60_6`,
`TOP60_BAND`, the Definition `TAIL2_END15`,
`TAIL2_END14_of60`, `ESC_ERA_LAW_60`; Loop.v
Part 4u adds `ESC_ITER_BIG8_60` /
`ESC_ITER_BIG8_60_step`.
Full clean rebuild of all **one hundred and four**
files passes (fresh copy `rebuild60/`; a first
attempt stopped at `Grind28ad` when a concurrently
running harness walk pushed the shared memory cap,
and a service restart interrupted the resumed run
at file 70 — it was resumed in the same fresh
copy; every file's
accepted build is untuned; all one hundred and four .vo
byte sizes identical to the working tree); the Phase 60 files' own 8 audits
and Loop.v's 61 audits report "Closed under the
global context" (315 closed audits across
all one hundred and four build logs, no Axioms sections); no
Admitted / Axiom / Parameter in the 49,480 lines
of .v sources. The checkpointed phase10
background run was not disturbed (read-only
checks only; its checkpoint/log timestamps
remain 2026-11-24), and neither were the Phase 56
slice queues; the Phase 58 queues were stopped
by hand for the Phase 60 compiles and the clean
rebuild — and relaunched after the rebuild
completed (driver log `phase58-work/queues-driver.log`; the
queues' checkpoints persist on disk, the same
stop-for-compiles pattern Phases 58/59 used).

**Phase 60 fix-up note.** The Phase 52–59 lessons
were applied from the start — CASCADE60 split
into twenty-two sub-lemmas, the numeral identities
factored into `NUM60X1`–`X66`, the repeat-list
identities as `REP60`, the factored S-forms and
closed side goals through VM-proved lemmas
(`S60f1`–`f4` / `S60a1` / `S60g1` / `S60g2` /
`S60h0`), and the TOP14 front reusing Grind27l's
`NUM59h`, Grind27j's `NUM59a`, Grind27h's `NUM59b`
/ `NUM59i` / `S59g1` / `S59g2` / `S59h0` verbatim.
Five NEW findings at the ~117.6M/136M-atom scale,
all fix-ups with no statement affected:
(1) **The Phase 59 NUM59a pattern (split the
addend, reshape by a variable-only ring identity,
evaluate the right-associated sum) does NOT scale
to 136M** — every two-chain evaluated comparison
OOMs there (the plain S-form `eqb` on
135985237 = S 135985236, the split+reshape route
for `135985236 = 2 * 67992616 + 4`, and the
reshaped-sum route alike; isolated probes at
5.9 GB). Two routes DO work at 136M: (a) the
**(V − 1)-form S-identities** — `V = S (V − 1)`
from `Nat.sub_1_r` + `Nat.succ_pred_pos` + one
single-chain `leb`, with the step lemmas
instantiated at s′ := (V − 1) (`NUM60e′` /
`NUM60i′`, ~3.4 GB each, one per file); (b) **div/mod
decomposition** at k = 2^20: `X = Y` from the two
single-chain vm lemmas `X / k = Y / k` and
`X mod k = Y mod k` (≤ ~4.9 GB for the pair),
combined symbolically through `Nat.div_mod_eq`
and variable-only ring lemmas, the sum sides
decomposed per summand and never evaluated whole
(`NUM60a`, `NUM60f′`, `NUM60h`, `NUM60j′`,
`NUM60k`, `NUM60m`, `NUM60m1`, `NUM60n`, `S60rv2`).
At most two evaluated lemmas per identity file
still (a third OOM'd one companion at 5,916 MB).
(2) **`lia` cannot relate closed `of_num_uint`
atoms, and closearith's lazy-`leb` fallback is a
conversion bomb at ≥ ~9M first-argument scale**:
`Nat.leb (9186421 + 2) 15931624 = true` and even
the plain `Nat.leb 9186423 15931624 = true` by
`reflexivity` OOM from a bare `Require Import
Arith` prelude (the lazy conversion re-derives
the digit chains through the `leb` recursion).
The safe discharge is the VM-cast route
`apply Nat.leb_le; vm_compute; reflexivity`
(the S60g pattern, ~1.8 GB at 16M) — CASCADE60's
step 660 (`CLEANG_odd` premise
`9186421 + 2 <= 15931624`) is discharged by the
pre-proved companion lemma `P660` (Grind28am.v).
Small-first-argument `leb` goals (the step
lemmas' `1 <= r` / `2 <= s` / `3 <= g` premises)
are unaffected. (3) **`replace … by sec_eq` on
symbolic stack patterns OOMs in the large
resident-set context**: the pattern
`((2 * j − 4, 2) :: (1, 1) :: repeat (1, 2)
(beta − 1))` explodes inside `replace` (the same
equality proved by `sec_eq` in isolation costs
327 MB, and the `replace` with the equality left
open or admitted explodes identically), while
`assert (E : … ) by sec_eq; rewrite <- E` costs
nothing measurable — the front and band stack
rewrites in Grind28l.v / Grind28o.v / Grind28p.v
use the assert+rewrite form. Closed-pattern
replaces (e.g. step 660's) are unaffected.
(4) **The per-file split ratchet tightens again
at 136M**: the cascade occupies seven files
(Grind28.v segments a–e, Grind28ah.v f–j,
Grind28j.v k–q, Grind28ai.v r, Grind28ak.v s1,
Grind28al.v s2, Grind28aj.v t–v + the assembly);
segment s — six steps at the deepest stacks —
OOM'd as a whole segment, as one lemma in a
shared file, and as two lemmas in one file
(`CASCADE60s1` alone peaks 5,750 MB). The
REP60/NUM60X prelude alone peaks 4,840 MB and is
split into its own file (Grind28ag.v) loaded as
.vo by every segment file. With the splits, the
assembly compiles at 466 MB and the closings at
~450 MB. (5) The closings' S-identities at 136M
are stated in (V − 1) form throughout
(`135985237 − 1`, `135985236 − 1`), so no closing
ever asks the kernel to convert a two-chain
equality at that scale.

**Phase 61 (2026-11-28): the TOP14 state's fifteenth
descent mechanised as a fixed parse; TAIL2_END15
proved for 135985240 ≤ j ≤ 407955720 and reduced to
the TOP15-state core TAIL2_END16.** Phase 60 left
the core TAIL2_END15 — the TOP14 totality at
r14 = 2j, j ≥ 135985240, where the GRIND15 pair
(r14 − 6, 2) at counter 135985236 exceeds the
`CLEANG_even` floor r14 ≤ 271970478 and the rounds
take the DIPDESC boundary a fifteenth time. Phase 61
traces that fifteenth descent in the new harness
`rocq/hsim61.py` (the classifier first validated
by exact reproduction of the Phase 60 classified
chain, 671 steps, 0 mismatches; the classified
chains at (135985240, 2) and (135985240, 3) are
1161 steps each to the era landing and identical
modulo the β tail over steps 1..1159 (the front
plus all 1153 cascade steps; the two closing steps
are β-dependent by design) — the parse is
(j, β)-uniform; the
TOP15 finals asserted verbatim at eight (j15, β)
points including the band edge j15 = 271970481,
A = 543940962; the sixteenth fence — the GRIND16
state and the DIPGRIND (271970478, r15′ − 543940962)
landing — asserted at j15 = 271970482 / 271970483 /
400000000; a primitive-step audit. NO span-sliced
walk queues were built this phase (the Phase
56/57/58 queues' remainders are still open; the
harness runs were interrupted repeatedly — two
OOM kills and several service restarts; the
β = 2 chain was resumed from its on-disk progress
each time and both chains completed; the
front at the canonical points is
covered by the classifier chains, and the
assembled evidence is in
`build-logs-61/hsim61-parts-summary.txt`. The
mechanisation below does not depend on those
queues: every CASCADE61 step statement was fixed
by the streaming classifier chains at β = 2 and
β = 3 before generation, and the files are
kernel-verified) and finds the fifteenth descent is
again a **fixed parse, uniform in (j, β)** — a
**long** one again (the CASCADE56/58/59/60 pattern):

- **TOP61_TO_TOP15**: TOP14's front (TUP +
  `hGRIND_even` 67992616 + TUP2_1 + TDN + TUP —
  the Phase 60 front verbatim, reusing Grind28h's
  `NUM60h`, Grind28ab's `NUM60a`, Grind28af's
  `NUM60b`, Grind28r's `NUM60i'` and `S60g1` /
  `S60g2` / `S60h0`) reaches GRIND15, and **DIPGRIND
  (135985236, 2(j − 135985239))** lands on the DIP15
  spine
  `HC [74737818; 10126538; 1236011; 698173; 177445;
  95640; 10129; 1243; 207; 19] 0 3 2
  ((1, 2)^135985236 ++ W)`,
  W = ((2(j − 135985239), 2) :: (1, 1) ::
  (1, 2)^(β − 1)).
- **CASCADE61** (a fixed parse of **1153 steps**;
  every frame and counter a literal; stated for an
  **arbitrary tail w**): 259 TUP, 169 TDN, 153 pop12,
  114 DIPGRIND, 92 TUP2_1, 71 hGRIND_even, 64 PUSH,
  47 PX2A, 42 POP, 30 TRANS2_1, 28 PUSHX,
  20 CLEANG_odd, 20 CLEANG_even, 15 PX2Bgen,
  15 PX2B0, 10 PX2A0, 4 hGRIND; the frame
  **grows from 9 to 13 blocks** (after Phase 59's
  11 → 9 shrink and Phase 60's 9 → 9 standstill) —
  landing at the **TOP15 state**
  `HB [47892099; 24915618; 1835911; 568849; 317482;
  29175; 9907; 6375; 799; 475; 93; 58; 5]
  147491795 1 271970479 W`.
- **TOP15 closes by the size of r15′ = 2(j −
  135985239)**: r15′ = 2 (**TOP61_2**: TRANS2_1 +
  CASCADE_POPFIN, A = 271970479 + β); r15′ = 4
  (**TOP61_4**: TUP + `hGRIND_even` 135985237 +
  TRANS2_2 + CASCADE_POPFIN, A = β + 2); r15′ = 6
  (**TOP61_6**: TUP + `hGRIND_even` 135985237 +
  TUP2_1 + TDN + TRANS2_1 + CASCADE_POPFIN,
  A = β + 4); and band 15, 8 ≤ r15′ ≤ 543940962
  (**TOP61_BAND**, r15′ = 2j15, 4 ≤ j15 ≤
  (271970479 + 2): TUP + `hGRIND_even` 135985237 +
  TUP2_1 + TDN + TUP
  onto GRIND16, then `CLEANG_even` at counter
  271970478 — the floor (r15′ − 8)/2 + 1 ≤ 271970478
  is exactly r15′ ≤ 543940962 — then TRANS2_1 +
  CASCADE_POPFIN, A = r15′ + β − 2).
- **The sixteenth fence**: at r15′ ≥ 543940964
  (j15 ≥ 271970482; TOP14 parameter j ≥ 407955721)
  the pair (r15′ − 6, 2) at counter 271970478 again
  exceeds the floor and the rounds take the
  DIPDESC boundary a sixteenth time; hsim61.py
  asserts the GRIND16 state and the sixteenth
  DIPGRIND landing there. The sixteenth descent
  is again expected to be a new cascade with
  different constants — the bands remain finite
  parses, not a cycle induction (the Phase 38
  strategic verdict, holding).

It is smaller than TAIL2_END15 on every axis: one
pair at one fixed TOP15 state (one full cycle below
the TOP14 state), and only the range j ≥ 407955721 in
TOP14 parameters — the whole range
135985240 ≤ j ≤ 407955720 is proved. The core's range
shrank from [135985240, ∞) to [407955721, ∞); the band
width grew again (135985239 → 271970481).
Stated plainly: **TAIL2_END15 does NOT fall outright
in Phase 61 — it is PROVED for
135985240 ≤ j ≤ 407955720 and reduced, above that, to
TAIL2_END16**: via **`TAIL2_END15_of61`** and
**`ESC_ERA_LAW_61`**, and Loop.v Part 4v's
**`ESC_ITER_BIG8_61` / `ESC_ITER_BIG8_61_step`**,
**H_LOOP's ESC side now rests on TAIL2_END16
alone**. The reduction chain CASCADE_LANDING →
CASCADE_STAGE4_BIG → CASCADE_STAGE4_TAIL →
TAIL2_BIG → TAIL2_END → TAIL2_END2 → TAIL2_END3 →
TAIL2_END4 → TAIL2_END5 → TAIL2_END6 → TAIL2_END7
→ TAIL2_END8 → TAIL2_END9 → TAIL2_END10 →
TAIL2_END11 → TAIL2_END12 → TAIL2_END13 →
TAIL2_END14 → TAIL2_END15 → TAIL2_END16
is fully mechanised. No F-20: every Phase 61
closing statement was machine-tested before
mechanisation, and the fence statements were
machine-tested at classify granularity (see the
fix-up note).

**Mechanised (new files Grind29.v, Grind29a.v,
Grind29ab.v, Grind29c1–c14.v, Grind29e1–e14.v,
Grind29g1–g24.v, Grind29h.v, Grind29j.v, Grind29l.v,
Grind29m.v, Grind29m1.v, Grind29m2.v, Grind29n.v,
Grind29o.v, Grind29p.v, Grind29rep.v, Grind29s.v —
66 files; Loop.v 2193 lines).**
`CASCADE61` (as the composition of the 42
consecutive sub-lemmas `CASCADE61a`–`CASCADE61ap`),
`TOP61_TO_TOP15`, `TOP61_2`, `TOP61_4`, `TOP61_6`,
`TOP61_BAND`, the Definition `TAIL2_END16`,
`TAIL2_END15_of61`, `ESC_ERA_LAW_61`; Loop.v
Part 4v adds `ESC_ITER_BIG8_61` /
`ESC_ITER_BIG8_61_step`.
Full clean rebuild of all **170**
files passes (fresh copy `rebuild61/`; every file's
accepted build is untuned; all 170 .vo
byte sizes identical to the working tree); the Phase 61 files' own 7
audits
and Loop.v's 61 audits report "Closed under the
global context" (322 closed audits across
all 170 build logs, no Axioms sections); no
Admitted / Axiom / Parameter in the 59503
of .v sources. The checkpointed phase10
background run was not disturbed (read-only
checks only; its checkpoint/log timestamps
remain 2026-11-24), and neither were the Phase 56
slice queues; the Phase 58 queues were stopped
by hand for the Phase 61 compiles and the clean
rebuild — and relaunched after the rebuild
completed (driver log `phase58-work/queues-driver.log`; the
queues' checkpoints persist on disk, the same
stop-for-compiles pattern Phases 58-60 used).

**Phase 61 fix-up note.** The Phase 52–60 lessons
were applied from the start — CASCADE61 split
into 42 sub-lemmas, the numeral identities
factored into `NUM61X*`, the repeat-list
identities as `REP61`, the factored S-forms and
closed side goals through pre-proved lemmas
(`S61f1`–`f3` / `S61a1` / `S61g1` / `S61g2` /
`S61h0`), and the TOP15 front reusing Grind28h's
`NUM60h`, Grind28ab's `NUM60a`, Grind28af's
`NUM60b` / `NUM60i'` / `S60g1` / `S60g2` / `S60h0` verbatim.
The phase's own new wall was the **abstract
literal**: at ~2.7 × 10^8 every numeral > 5000 is
parsed as a `Nat.of_num_uint` application, and any
*tactic evaluation* of such a literal materialises
a unary chain of ~4 GB (the Phase 60 routes —
`eqb`/`vm_compute` identities, div/mod by
`Nat.divmod`'s value recursion, `closearith`'s
boolean-leb fallback, even a kernel conversion
`271970479 + 2 ≡ 271970481` — all OOM at this
scale, and plain `lia` cannot read the atoms at
all). The working replacement, used uniformly for
the `Grind29c*` div/mod certificates, the
`NUM61X` identities, the `S61r` singletons, the
`S61*` premises and the segment files'
`closearith`: **the Horner route** — `cbn` unfolds
the literal into its digit fold over small atoms
(`Nat.of_num_uint` / `Nat.of_uint` /
`Nat.of_uint_acc` only), `Nat.tail_mul_spec`
rewrites the folds to ordinary products, and
`nia` finishes in binary; div/mod values then
follow from `Nat.div_unique` / `Nat.mod_unique`
with NO evaluation anywhere. Two statement-level
adjustments keep kernel conversions syntactic:
`TOP61_BAND`'s bound is stated as
`j ≤ (271970479 + 2)`, not the folded numeral, and
the fence was verified at classify granularity
(the primitive walker decomposes inside the
sixteenth DIPGRIND span and its residue pairs
accumulate past the memory limit; every classify
step is a proved segment, so occurrence carries
over). With the Horner route the whole Phase 61
arithmetic compiles in seconds per file; the
only slow files are the legacy-weight segment
closures and Loop.v itself.


**Phase 62 (2026-11-28): the TOP15 state's sixteenth
descent mechanised as a fixed parse; TAIL2_END16
proved for 271970482 ≤ j ≤ 867619040 and reduced to
the TOP16-state core TAIL2_END17.** Phase 61 left
the core TAIL2_END16 — the TOP15 totality at
r15 = 2j, j ≥ 271970482, where the GRIND16 pair
(r15 − 6, 2) at counter 271970478 exceeds the
`CLEANG_even` floor r15 ≤ 543940962 and the rounds
take the DIPDESC boundary a sixteenth time. Phase 62
traces that sixteenth descent in the new harness
`rocq/hsim62.py` (the classifier first validated
by exact reproduction of the Phase 61 classified
chain, 1161 steps, 0 mismatches; the classified
chains at (271970482, 2) and (271970482, 3) are
758 steps each to the era landing and identical
modulo the β tail over steps 1..756 (the front
plus all 750 cascade steps; the two closing steps
are β-dependent by design) — the parse is
(j, β)-uniform; the
TOP16 finals asserted verbatim at eight (j16, β)
points including the band edge j16 = 595648559,
A = 1191297118; the seventeenth fence — the GRIND17
state and the DIPGRIND (595648556, r16′ − 1191297118)
landing — asserted at j16 = 595648560 / 595648561 /
800000000; a primitive-step audit. NO span-sliced
walk queues were built this phase (the Phase
56/57/58 queues' remainders are still open; the
harness runs were interrupted repeatedly — the
tuple classifier OOM-killed on the 272M-pair
stacks and several service restarts hit the
validation run, which was checkpoint-resumed to
completion; the β = 2 and β = 3 chains were then
produced by the validated RLE stepper described
in the fix-up note, and the
front at the canonical points is
covered by those chains, and the
assembled evidence is in
`build-logs-62/hsim62-parts-summary.txt`. The
mechanisation below does not depend on those
queues: every CASCADE62 step statement was fixed
by the chains at β = 2 and β = 3 before generation, and the files are
kernel-verified) and finds the sixteenth descent is
again a **fixed parse, uniform in (j, β)** — a
**shorter** one this time (against the
CASCADE56/58/59/60/61 pattern of long parses):

- **TOP62_TO_TOP16**: TOP15's front (TUP +
  `hGRIND_even` 135985237 + TUP2_1 + TDN + TUP —
  the Phase 61 front verbatim, reusing Grind29h's
  `NUM61h`, Grind29a's and Grind29ab's `NUM61a` /
  `NUM61b` / `NUM61i'` and `S61g1` / `S61g2` /
  `S61h0`) reaches GRIND16, and **DIPGRIND
  (271970478, 2(j − 271970481))** lands on the DIP16
  spine
  `HC [147491795; 47892099; 24915618; 1835911;
  568849; 317482; 29175; 9907; 6375; 799; 475; 93;
  58; 5] 0 3 2 ((1, 2)^271970478 ++ W)`,
  W = ((2(j − 271970481), 2) :: (1, 1) ::
  (1, 2)^(β − 1)).
- **CASCADE62** (a fixed parse of **750 steps**;
  every frame and counter a literal; stated for an
  **arbitrary tail w**): 168 TUP, 108 TDN, 98 pop12,
  73 DIPGRIND, 60 TUP2_1, 47 hGRIND_even, 41 PUSH,
  33 PX2A, 29 POP, 19 TRANS2_1, 16 PUSHX,
  15 CLEANG_even, 13 CLEANG_odd, 11 PX2Bgen,
  10 PX2B0, 5 hGRIND, 4 PX2A0; the frame
  **stays at 13 blocks** (after Phase 59's
  11 → 9 shrink, Phase 60's 9 → 9 standstill and
  Phase 61's 9 → 13 growth) —
  landing at the **TOP16 state**
  `HB [60654542; 9546949; 4860546; 349423; 101323;
  57668; 5526; 626; 189; 112; 33; 19; 0]
  367754682 1 595648557 W`.
- **TOP16 closes by the size of r16′ = 2(j −
  271970481)**: r16′ = 2 (**TOP62_2**: TRANS2_1 +
  CASCADE_POPFIN, A = 595648557 + β); r16′ = 4
  (**TOP62_4**: TUP + `hGRIND_even` 297824276 +
  TRANS2_2 + CASCADE_POPFIN, A = β + 2); r16′ = 6
  (**TOP62_6**: TUP + `hGRIND_even` 297824276 +
  TUP2_1 + TDN + TRANS2_1 + CASCADE_POPFIN,
  A = β + 4); and band 16, 8 ≤ r16′ ≤ 1191297118
  (**TOP62_BAND**, r16′ = 2j16, 4 ≤ j16 ≤
  (595648557 + 2): TUP + `hGRIND_even` 297824276 +
  TUP2_1 + TDN + TUP
  onto GRIND17, then `CLEANG_even` at counter
  595648556 — the floor (r16′ − 8)/2 + 1 ≤ 595648556
  is exactly r16′ ≤ 1191297118 — then TRANS2_1 +
  CASCADE_POPFIN, A = r16′ + β − 2).
- **The seventeenth fence**: at r16′ ≥ 1191297120
  (j16 ≥ 595648560; TOP15 parameter j ≥ 867619041)
  the pair (r16′ − 6, 2) at counter 595648556 again
  exceeds the floor and the rounds take the
  DIPDESC boundary a seventeenth time; hsim62.py
  asserts the GRIND17 state and the seventeenth
  DIPGRIND landing there. The seventeenth descent
  is again expected to be a new cascade with
  different constants — the bands remain finite
  parses, not a cycle induction (the Phase 38
  strategic verdict, holding).

It is smaller than TAIL2_END16 on every axis: one
pair at one fixed TOP16 state (one full cycle below
the TOP15 state), and only the range j ≥ 867619041 in
TOP15 parameters — the whole range
271970482 ≤ j ≤ 867619040 is proved. The core's range
shrank from [271970482, ∞) to [867619041, ∞); the band
width grew again (271970481 → 595648559).
Stated plainly: **TAIL2_END16 does NOT fall outright
in Phase 62 — it is PROVED for
271970482 ≤ j ≤ 867619040 and reduced, above that, to
TAIL2_END17**: via **`TAIL2_END16_of62`** and
**`ESC_ERA_LAW_62`**, and Loop.v Part 4w's
**`ESC_ITER_BIG8_62` / `ESC_ITER_BIG8_62_step`**,
**H_LOOP's ESC side now rests on TAIL2_END17
alone**. The reduction chain CASCADE_LANDING →
CASCADE_STAGE4_BIG → CASCADE_STAGE4_TAIL →
TAIL2_BIG → TAIL2_END → TAIL2_END2 → TAIL2_END3 →
TAIL2_END4 → TAIL2_END5 → TAIL2_END6 → TAIL2_END7
→ TAIL2_END8 → TAIL2_END9 → TAIL2_END10 →
TAIL2_END11 → TAIL2_END12 → TAIL2_END13 →
TAIL2_END14 → TAIL2_END15 → TAIL2_END16 → TAIL2_END17
is fully mechanised. No F-20: every Phase 62
closing statement was machine-tested before
mechanisation, and the fence statements were
machine-tested at classify granularity (see the
fix-up note).

**Mechanised (new files Grind30.v, Grind30a.v,
Grind30ab.v, Grind30c1–c15.v, Grind30e1–e16.v,
Grind30g1–g15.v, Grind30h.v, Grind30j.v, Grind30l.v,
Grind30m.v, Grind30m1–m3.v, Grind30n.v,
Grind30o.v, Grind30p.v, Grind30rep.v, Grind30s.v —
61 files; Loop.v 2255 lines).**
`CASCADE62` (as the composition of the 27
consecutive sub-lemmas `CASCADE62a`–`CASCADE62aa`),
`TOP62_TO_TOP16`, `TOP62_2`, `TOP62_4`, `TOP62_6`,
`TOP62_BAND`, the Definition `TAIL2_END17`,
`TAIL2_END16_of62`, `ESC_ERA_LAW_62`; Loop.v
Part 4w adds `ESC_ITER_BIG8_62` /
`ESC_ITER_BIG8_62_step`.
Full clean rebuild of all **231**
files passes (fresh copy `rebuild62/`; every file's
accepted build is untuned; all 231 .vo
byte-identical to the working tree); the Phase 62 files' own 7
audits
and Loop.v's 61 audits report "Closed under the
global context" (329 closed audits across
all 231 build logs, no Axioms sections); no
Admitted / Axiom / Parameter in the 66,760 lines
of .v sources. The checkpointed phase10
background run was not disturbed (read-only
checks only; its checkpoint/log timestamps
remain 2026-11-24), and neither were the Phase 56
slice queues; the Phase 58 queues were stopped
by hand for the Phase 62 compiles and the clean
rebuild — and relaunched after the rebuild
completed (driver log `phase58-work/queues-driver.log`; the
queues' checkpoints persist on disk, the same
stop-for-compiles pattern Phases 58-61 used).

**Phase 62 fix-up note.** The Phase 61 lessons
were applied from the start — CASCADE62 split
into 27 sub-lemmas, the numeral identities
factored into `NUM62X*`, the repeat-list
identities as `REP62`, the factored S-forms and
closed side goals through pre-proved lemmas
(`S62f1`–`f3` / `S62a1` / `S62g1` / `S62g2` /
`S62h0`), the TOP16 front reusing Grind29h's
`NUM61h`, Grind29a's / Grind29ab's `NUM61a` /
`NUM61b` / `NUM61i'` and `S61g1` / `S61g2` /
`S61h0` verbatim, and the **Horner route**
throughout for the `Grind30c*` div/mod
certificates, the `NUM62X` identities, the `S62r`
singletons, the `S62*` premises and the segment
files' `closearith`; `TOP62_BAND`'s bound is
stated as `j ≤ (595648557 + 2)`, not the folded
numeral, keeping kernel conversions syntactic.
The phase's own new wall was **classifier
memory**: at 272M pairs the validated tuple
classifier's step transient (argument + slice +
result ≈ 3 stack copies ≈ 6.2 GB) exceeds this
cell's contended memory limit — it completed
only the six front steps of the β = 2 chain
(kept as `phase62-work/chain62_classify_partial.jsonl`)
before repeated OOM kills. Chain discovery
therefore moved to `phase62-work/rle_classify.py`,
a branch-for-branch transcription of `classify`
over run-length-encoded stacks (every classifier
branch touches only the first ≤ 3 pairs and
prepends ≤ 4 pairs or an `SP(A)` run, so the RLE
form is exact), validated by **exact reproduction
of the Phase 59, 60 and 61 classified chains at
β = 2 and β = 3 — 4852 steps, 0 mismatches** —
and the Phase 62 chains' first six steps agree
with the tuple classifier's partial chain
exactly, step 7 (PX2A onto A = 47892098,
g0 = 147491793) with an isolated classifier run.
The classifier validation itself (exact
reproduction of the Phase 61 chain, 1161 steps)
was run in a checkpointed, tuple-equality form
after two service restarts and completed with
0 mismatches. The fence was verified at classify
granularity (the primitive walker decomposes
inside the seventeenth DIPGRIND span and its
residue pairs accumulate past the memory limit;
every classify step is a proved segment, so
occurrence carries over); the fence's third test
point moved from 400000000 to 800000000, since
400000000 lies inside this phase's band
(j16 ≤ 595648559). One arithmetic adjustment:
`NUM62a`'s summand decomposition has **no carry**
this phase (2 · 28692 + 4 = 57388 < 1048576), so
the Phase 61 (k + r) split form does not exist
and the recombination finishes via the small
identity `E62a2` (284 + 284 = 568) instead of
`R62a2`. With these, the whole Phase 62
arithmetic compiles in seconds per file; the
only slow files are the legacy-weight segment
closures and Loop.v itself.

**Phase 63 (2026-11-28): the TOP16 state's seventeenth
descent mechanised as a fixed parse; TAIL2_END17
proved for 595648560 ≤ j ≤ 1786945680 and reduced to
the TOP17-state core TAIL2_END18.** Phase 62 left
the core TAIL2_END17 — the TOP16 totality at
r16 = 2j, j ≥ 595648560, where the GRIND17 pair
(r16 − 6, 2) at counter 595648556 exceeds the
`CLEANG_even` floor r16 ≤ 1191297118 and the rounds
take the DIPDESC boundary a seventeenth time. Phase 63
traces that seventeenth descent in the new harness
`rocq/hsim63.py` (the RLE stepper first validated
by exact reproduction of the Phase 62 classified
chains, 758 steps at β = 2 and β = 3, and of the
Phase 59/60/61 chains — 6368 steps in total,
0 mismatches; the classified chains at
(595648560, 2) and (595648560, 3) are 25 steps each
to the era landing and identical modulo the β tail
over steps 1..23 (the front plus all 17 cascade
steps; the two closing steps are β-dependent by
design) — the parse is (j, β)-uniform; the
TOP17 finals asserted verbatim at eight (j17, β)
points including the band edge j17 = 1191297121,
A = 2382594242 — seven walked primitively, the
band edge at classify granularity (see the fix-up
note); the eighteenth fence — the GRIND18 state
and the DIPGRIND (1191297118, r17 − 2382594242)
landing — asserted at j17 = 1191297122 /
1191297123 / 1600000000 at classify granularity;
a primitive-step audit. NO span-sliced walk queues
were built this phase (the Phase 56/57/58 queues'
remainders are still open; the assembled evidence
is in `build-logs-63/hsim63-parts-summary.txt`. The
mechanisation below does not depend on those
queues: every CASCADE63 step statement was fixed
by the chains at β = 2 and β = 3 before generation,
and the files are kernel-verified) and finds the
seventeenth descent is again a **fixed parse,
uniform in (j, β)** — a **very short** one this
time (against the CASCADE56/58/59/60/61/62 pattern
of long parses):

- **TOP63_TO_TOP17**: TOP16's front (TUP +
  `hGRIND_even` 297824276 + TUP2_1 + TDN + TUP —
  the Phase 62 front verbatim, reusing Grind30h's
  `NUM62h`, Grind30a's and Grind30ab's `NUM62a` /
  `NUM62b` / `NUM62i'` and `S62g1` / `S62g2` /
  `S62h0`) reaches GRIND17, and **DIPGRIND
  (595648556, 2(j − 595648559))** lands on the DIP17
  spine
  `HC [367754682; 60654542; 9546949; 4860546;
  349423; 101323; 57668; 5526; 626; 189; 112; 33;
  19; 0] 0 3 2 ((1, 2)^595648556 ++ W)`,
  W = ((2(j − 595648559), 2) :: (1, 1) ::
  (1, 2)^(β − 1)).
- **CASCADE63** (a fixed parse of **17 steps**;
  every frame and counter a literal; stated for an
  **arbitrary tail w**): 3 TUP, 2 TDN, 2 PX2A,
  2 pop12, 1 PUSH, 1 DIPGRIND, 1 hGRIND, 1 POP,
  1 hGRIND_even, 1 TUP2_1, 1 CLEANG_even,
  1 TRANS2_1; the frame **shrank to 12 blocks**
  (after Phase 59's 11 → 9 shrink, Phase 60's
  9 → 9 standstill, Phase 61's 9 → 13 growth and
  Phase 62's 13 → 13 standstill) —
  landing at the **TOP17 state**
  `HB [130856035; 65515088; 349423; 101323; 57668;
  5526; 626; 189; 112; 33; 19; 0]
  842094153 1 1191297119 W`.
- **TOP17 closes by the size of r17 = 2(j −
  595648559)**: r17 = 2 (**TOP63_2**: TRANS2_1 +
  CASCADE_POPFIN, A = 1191297119 + β); r17 = 4
  (**TOP63_4**: TUP + `hGRIND_even` 595648557 +
  TRANS2_2 + CASCADE_POPFIN, A = β + 2); r17 = 6
  (**TOP63_6**: TUP + `hGRIND_even` 595648557 +
  TUP2_1 + TDN + TRANS2_1 + CASCADE_POPFIN,
  A = β + 4); and band 17, 8 ≤ r17 ≤ 2382594242
  (**TOP63_BAND**, r17 = 2j17, 4 ≤ j17 ≤
  (1191297119 + 2): TUP + `hGRIND_even` 595648557 +
  TUP2_1 + TDN + TUP
  onto GRIND18, then `CLEANG_even` at counter
  1191297118 — the floor (r17 − 8)/2 + 1 ≤ 1191297118
  is exactly r17 ≤ 2382594242 — then TRANS2_1 +
  CASCADE_POPFIN, A = r17 + β − 2).
- **The eighteenth fence**: at r17 ≥ 2382594244
  (j17 ≥ 1191297122; TOP16 parameter j ≥ 1786945681)
  the pair (r17 − 6, 2) at counter 1191297118 again
  exceeds the floor and the rounds take the
  DIPDESC boundary an eighteenth time; hsim63.py
  asserts the GRIND18 state and the eighteenth
  DIPGRIND landing there. The eighteenth descent
  is again expected to be a new cascade with
  different constants — the bands remain finite
  parses, not a cycle induction (the Phase 38
  strategic verdict, holding).

It is smaller than TAIL2_END17 on every axis: one
pair at one fixed TOP17 state (one full cycle below
the TOP16 state), and only the range j ≥ 1786945681 in
TOP16 parameters — the whole range
595648560 ≤ j ≤ 1786945680 is proved. The core's range
shrank from [595648560, ∞) to [1786945681, ∞); the band
width grew again (595648559 → 1191297121).
Stated plainly: **TAIL2_END17 does NOT fall outright
in Phase 63 — it is PROVED for
595648560 ≤ j ≤ 1786945680 and reduced, above that, to
TAIL2_END18**: via **`TAIL2_END17_of63`** and
**`ESC_ERA_LAW_63`**, and Loop.v Part 4x's
**`ESC_ITER_BIG8_63` / `ESC_ITER_BIG8_63_step`**,
**H_LOOP's ESC side now rests on TAIL2_END18
alone**. The reduction chain CASCADE_LANDING →
CASCADE_STAGE4_BIG → CASCADE_STAGE4_TAIL →
TAIL2_BIG → TAIL2_END → TAIL2_END2 → TAIL2_END3 →
TAIL2_END4 → TAIL2_END5 → TAIL2_END6 → TAIL2_END7
→ TAIL2_END8 → TAIL2_END9 → TAIL2_END10 →
TAIL2_END11 → TAIL2_END12 → TAIL2_END13 →
TAIL2_END14 → TAIL2_END15 → TAIL2_END16 → TAIL2_END17
→ TAIL2_END18
is fully mechanised. No F-21: every Phase 63
closing statement was machine-tested before
mechanisation, and the fence statements (and the
band edge) were machine-tested at classify
granularity (see the fix-up note).

**Mechanised (new files Grind31.v, Grind31a.v,
Grind31ab.v, Grind31c1–c15.v, Grind31e1–e17.v,
Grind31g1–g2.v, Grind31h.v, Grind31j.v, Grind31l.v,
Grind31m.v, Grind31m1–m3.v, Grind31n.v,
Grind31o.v, Grind31p.v, Grind31rep.v, Grind31s.v —
49 files; Loop.v 2317 lines).**
`CASCADE63` (as the composition of the 4
consecutive sub-lemmas `CASCADE63a`–`CASCADE63d`),
`TOP63_TO_TOP17`, `TOP63_2`, `TOP63_4`, `TOP63_6`,
`TOP63_BAND`, the Definition `TAIL2_END18`,
`TAIL2_END17_of63`, `ESC_ERA_LAW_63`; Loop.v
Part 4x adds `ESC_ITER_BIG8_63` /
`ESC_ITER_BIG8_63_step`.
Full clean rebuild of all **280**
files passes (fresh copy `rebuild63/`; every file's
accepted build is untuned; all 280 .vo
byte-identical to the working tree); the Phase 63 files' own 7
audits
and Loop.v's 61 audits report "Closed under the
global context" (336 closed audits across
all 280 build logs, no Axioms sections); no
Admitted / Axiom / Parameter in the 68,912 lines
of .v sources. The checkpointed phase10
background run was not disturbed (read-only
checks only; its checkpoint/log timestamps
remain 2026-11-24), and neither were the Phase 56
slice queues; the Phase 58 queues were stopped
by hand for the Phase 63 compiles and the clean
rebuild — and relaunched after the rebuild
completed (driver log `phase58-work/queues-driver.log`; the
queues' checkpoints persist on disk, the same
stop-for-compiles pattern Phases 58-62 used).

**Phase 63 fix-up note.** The Phase 62 lessons
were applied from the start — CASCADE63 split
into 4 sub-lemmas, the numeral identities
factored into `NUM63X*`, the repeat-list
identities as `REP63`, the factored S-forms and
closed side goals through pre-proved lemmas
(`S63f1`–`f3` / `S63a1` / `S63g1` / `S63g2` /
`S63h0`), the TOP17 front reusing Grind30h's
`NUM62h`, Grind30a's / Grind30ab's `NUM62a` /
`NUM62b` / `NUM62i'` and `S62g1` / `S62g2` /
`S62h0` verbatim, and the **Horner route**
throughout for the `Grind31c*` div/mod
certificates, the `NUM63X` identities, the `S63r`
singletons, the `S63*` premises and the segment
files' `closearith`; `TOP63_BAND`'s bound is
stated as `j ≤ (1191297119 + 2)`, not the folded
numeral, keeping kernel conversions syntactic.
The phase's own new walls were **memory, twice
over**. First, the P-lemma route: the
`Nat.leb_le` + `vm_compute` discharge of the
pre-proved floor premises (the pattern of Phases
56–62) OOM-kills at this phase's scale — the
unary `leb` chain at `123222794 + 1 ≤ 130856034`
was measured at 5.1 GB and still growing when
killed (the Phase 62 case at 9.6 × 10^7 still
fits) — so all four `P63` premises are proved by
the Horner route instead (the Grind31h S-lemma
route), in `Grind31m1`–`Grind31m3`; the statements
are unchanged, and the generator (gen63.py)
records the reason. Second, the band edge: the
primitive walker from `TOP17(1191297121, 2)`
materialises the `SP(1191297118)` run as a
~9.5 GB tuple list and OOM-kills (before being
stopped it also killed a neighbouring compile);
the band-edge final was therefore verified at
classify granularity with the validated RLE
stepper — the walk TUP, `hGRIND_even` 595648557,
TUP2_1, TDN, TUP, `CLEANG_even` 1191297117,
TRANS2_1, pop12 lands exactly on
`HB [1191297119; 842094153; TOP17F] 2382594242 1 5 []`
— the same carry-over argument as the fence
(every classify step is a proved segment, so
occurrence carries over). The fence was verified
at classify granularity as in Phases 61/62; its
third test point is 1600000000, chosen outside
this phase's band (j17 ≤ 1191297121). One
arithmetic non-event: `NUM63a`'s summand
decomposition has **no carry** (2 · 57389 + 4 =
114782, exactly `(SH17 − 1) mod 2^20`), so the
recombination finishes via the small identity
`E63a2` (568 + 568 = 1136) instead of `R63a2`,
as in Phase 62. With these, the whole Phase 63
arithmetic compiles in seconds per file; the
only slow files are the legacy-weight segment
closures and Loop.v itself.

**Phase 64 (2026-11-29): the TOP17 state's eighteenth
descent mechanised as a fixed parse; TAIL2_END18
proved for 1191297122 ≤ j ≤ 3650849296 and reduced to
the TOP18-state core TAIL2_END19.** Phase 63 left
the core TAIL2_END18 — the TOP17 totality at
r17 = 2j, j ≥ 1191297122, where the GRIND18 pair
(r17 − 6, 2) at counter 1191297118 exceeds the
`CLEANG_even` floor r17 ≤ 2382594242 and the rounds
take the DIPDESC boundary an eighteenth time. Phase 64
traces that eighteenth descent in the new harness
`rocq/hsim64.py` (the RLE stepper first validated
by exact reproduction of the Phase 63 classified
chains, 25 steps at β = 2 and β = 3, of the Phase 62
chains, 758 steps at each β, and of the Phase
59/60/61 chains — 6418 steps in total,
0 mismatches; the classified chains at
(1191297122, 2) and (1191297122, 3) are 3089 steps each
to the era landing and identical modulo the β tail
over steps 1..3087 (the front plus all 3081 cascade
steps; the two closing steps are β-dependent by
design — TRANS2_1 then pop12 (β − 1)) — the parse is
(j, β)-uniform; the
TOP18 finals asserted verbatim at eight (j18, β)
points including the band edge j18 = 2439552175,
A = 4879104350 — seven walked primitively, the
band edge at classify granularity (see the fix-up
note); the nineteenth fence — the GRIND19 state
and the DIPGRIND (2439552172, r18 − 4879104350)
landing — asserted at j18 = 2439552176 /
2439552177 / 3200000000 at classify granularity;
a primitive-step audit. NO span-sliced walk queues
were built this phase (the Phase 56/57/58 queues'
remainders are still open; the assembled evidence
is in `build-logs-64/hsim64-parts-summary.txt`. The
mechanisation below does not depend on those
queues: every CASCADE64 step statement was fixed
by the chains at β = 2 and β = 3 before generation,
and the files are kernel-verified) and finds the
eighteenth descent is again a **fixed parse,
uniform in (j, β)** — a **long** one this time
(against CASCADE63's exceptional 17 steps; back to
the CASCADE56/58/59/60/61/62 pattern of long parses):

- **TOP64_TO_TOP18**: TOP17's front (TUP +
  `hGRIND_even` 595648557 + TUP2_1 + TDN + TUP —
  the Phase 63 front verbatim, reusing Grind31h's
  `S63h0` / `S63g1` / `S63g2`, Grind31a's
  `NUM63h` / `NUM63b` / `NUM63i'` and Grind31ab's
  `NUM63a`) reaches GRIND18, and **DIPGRIND
  (1191297118, 2(j − 1191297121))** lands on the DIP18
  spine
  `HC [842094153; 130856035; 65515088; 349423;
  101323; 57668; 5526; 626; 189; 112; 33; 19; 0]
  0 3 2 ((1, 2)^1191297118 ++ W)`,
  W = ((2(j − 1191297121), 2) :: (1, 1) ::
  (1, 2)^(β − 1)).
- **CASCADE64** (a fixed parse of **3081 steps**;
  every frame and counter a literal; stated for an
  **arbitrary tail w**): 694 TUP, 443 TDN, 398 pop12,
  305 DIPGRIND, 237 TUP2_1, 200 hGRIND_even,
  174 PUSH, 138 PX2A, 111 POP, 81 TRANS2_1,
  68 PUSHX, 59 CLEANG_even, 45 CLEANG_odd, 37 PX2B0,
  36 PX2Bgen, 27 PX2A0, 17 hGRIND, 11 TRANS2_2;
  the frame **grew to 13 blocks**
  (after Phase 59's 11 → 9 shrink, Phase 60's
  9 → 9 standstill, Phase 61's 9 → 13 growth,
  Phase 62's 13 → 13 standstill and Phase 63's
  13 → 12 shrink) —
  landing at the **TOP18 state**
  `HB [335853941; 68161605; 37351354; 9823275;
  5805225; 994087; 525874; 62734; 13141; 6734; 532;
  64; 5]
  1714721272 1 2439552173 W`.
- **TOP18 closes by the size of r18 = 2(j −
  1191297121)**: r18 = 2 (**TOP64_2**: TRANS2_1 +
  CASCADE_POPFIN, A = 2439552173 + β); r18 = 4
  (**TOP64_4**: TUP + `hGRIND_even` 1219776084 +
  TRANS2_2 + CASCADE_POPFIN, A = β + 2); r18 = 6
  (**TOP64_6**: TUP + `hGRIND_even` 1219776084 +
  TUP2_1 + TDN + TRANS2_1 + CASCADE_POPFIN,
  A = β + 4); and band 18, 8 ≤ r18 ≤ 4879104350
  (**TOP64_BAND**, r18 = 2j18, 4 ≤ j18 ≤
  (2439552173 + 2): TUP + `hGRIND_even` 1219776084 +
  TUP2_1 + TDN + TUP
  onto GRIND19, then `CLEANG_even` at counter
  2439552172 — the floor (r18 − 8)/2 + 1 ≤ 2439552172
  is exactly r18 ≤ 4879104350 — then TRANS2_1 +
  CASCADE_POPFIN, A = r18 + β − 2).
- **The nineteenth fence**: at r18 ≥ 4879104352
  (j18 ≥ 2439552176; TOP17 parameter j ≥ 3650849297)
  the pair (r18 − 6, 2) at counter 2439552172 again
  exceeds the floor and the rounds take the
  DIPDESC boundary a nineteenth time; hsim64.py
  asserts the GRIND19 state and the nineteenth
  DIPGRIND landing there. The nineteenth descent
  is again expected to be a new cascade with
  different constants — the bands remain finite
  parses, not a cycle induction (the Phase 38
  strategic verdict, holding).

It is smaller than TAIL2_END18 on every axis: one
pair at one fixed TOP18 state (one full cycle below
the TOP17 state), and only the range j ≥ 3650849297 in
TOP17 parameters — the whole range
1191297122 ≤ j ≤ 3650849296 is proved. The core's range
shrank from [1191297122, ∞) to [3650849297, ∞); the band
width grew again (1191297121 → 2439552175).
Stated plainly: **TAIL2_END18 does NOT fall outright
in Phase 64 — it is PROVED for
1191297122 ≤ j ≤ 3650849296 and reduced, above that, to
TAIL2_END19**: via **`TAIL2_END18_of64`** and
**`ESC_ERA_LAW_64`**, and Loop.v Part 4y's
**`ESC_ITER_BIG8_64` / `ESC_ITER_BIG8_64_step`**,
**H_LOOP's ESC side now rests on TAIL2_END19
alone**. The reduction chain CASCADE_LANDING →
CASCADE_STAGE4_BIG → CASCADE_STAGE4_TAIL →
TAIL2_BIG → TAIL2_END → TAIL2_END2 → TAIL2_END3 →
TAIL2_END4 → TAIL2_END5 → TAIL2_END6 → TAIL2_END7
→ TAIL2_END8 → TAIL2_END9 → TAIL2_END10 →
TAIL2_END11 → TAIL2_END12 → TAIL2_END13 →
TAIL2_END14 → TAIL2_END15 → TAIL2_END16 → TAIL2_END17
→ TAIL2_END18 → TAIL2_END19
is fully mechanised. No F-21: every Phase 64
closing statement was machine-tested before
mechanisation, and the fence statements (and the
band edge) were machine-tested at classify
granularity (see the fix-up note).

**Mechanised (new files Grind32.v, Grind32a.v,
Grind32ab.v, Grind32c1–c15.v, Grind32e1–e58.v,
Grind32g1–g55.v, Grind32h.v, Grind32j.v, Grind32l.v,
Grind32m.v, Grind32m1–m6.v, Grind32n.v,
Grind32o.v, Grind32p.v, Grind32rep.v, Grind32s.v —
146 files; Loop.v 2381 lines).**
`CASCADE64` (as the composition of the 100
consecutive sub-lemmas `CASCADE64a`–`CASCADE64cv`),
`TOP64_TO_TOP18`, `TOP64_2`, `TOP64_4`, `TOP64_6`,
`TOP64_BAND`, the Definition `TAIL2_END19`,
`TAIL2_END18_of64`, `ESC_ERA_LAW_64`; Loop.v
Part 4y adds `ESC_ITER_BIG8_64` /
`ESC_ITER_BIG8_64_step`.
Full clean rebuild of all **426**
files passes (fresh copy `rebuild64/`; every file's
accepted build is untuned; all 426 .vo
byte-identical to the working tree); the Phase 64 files' own 7
audits
and Loop.v's 61 audits report "Closed under the
global context" (343 closed audits across
all 426 build logs, no Axioms sections); no
Admitted / Axiom / Parameter in the 93,019 lines
of .v sources. The checkpointed phase10
background run was not disturbed (read-only
checks only; its checkpoint/log timestamps
remain 2026-11-24), and neither were the Phase 56
slice queues; the Phase 58 queues were stopped
by hand for the Phase 64 compiles and the clean
rebuild — and relaunched after the rebuild
completed (driver log `phase58-work/queues-driver.log`; the
queues' checkpoints persist on disk, the same
stop-for-compiles pattern Phases 58-63 used).

**Phase 64 fix-up note.** The Phase 63 lessons
were applied from the start — CASCADE64 split
into 100 sub-lemmas, the numeral identities
factored into `NUM64X*`, the repeat-list
identities as `REP64`, the factored S-forms and
closed side goals through pre-proved lemmas
(`S64f1`–`f3` / `S64a1` / `S64g1` / `S64g2` /
`S64h0`), the TOP18 front reusing Grind31h's
`S63h0` / `S63g1` / `S63g2`, Grind31a's
`NUM63h` / `NUM63b` / `NUM63i'` and Grind31ab's
`NUM63a` verbatim, and the **Horner route**
throughout for the `Grind32c*` div/mod
certificates, the `NUM64X` identities, the `S64r`
singletons, the `P64` premises and the segment
files' `closearith` (the P-lemma `Nat.leb_le` +
`vm_compute` route of Phases 56–62 OOM-kills at
this phase's ~2.4 × 10^9 premise scale, as Phase
63 established at 1.3 × 10^8); `TOP64_BAND`'s bound is
stated as `j ≤ (2439552173 + 2)`, not the folded
numeral, keeping kernel conversions syntactic.
The phase's own walls were again memory, in the
same two places as Phases 61–63. First, the band
edge: the primitive walker from `TOP18(2439552175, 2)`
materialises the `SP(2439552172)` run as a
~2.4G-pair tuple list and OOM-kills in this cell;
the band-edge final was therefore verified at
classify granularity with the validated RLE
stepper — the walk TUP, `hGRIND_even` 1219776084,
TUP2_1, TDN, TUP, `CLEANG_even` 2439552171,
TRANS2_1, pop12 lands exactly on
`HB [2439552173; 1714721272; TOP18F] 4879104350 1 5 []`
— the same carry-over argument as the fence
(every classify step is a proved segment, so
occurrence carries over). The fence was verified
at classify granularity as in Phases 61–63; its
third test point is 3200000000, chosen outside
this phase's band (j18 ≤ 2439552175). One
arithmetic non-event: `NUM64a`'s summand
decomposition has **no carry** (2 · 282196 + 4 =
564396, exactly `(SH18 − 1) mod 2^20`), so the
recombination finishes via the small identity
`E64a2` (1163 + 1163 = 2326) instead of `R64a2`,
as in Phases 62/63. One generation slip, caught
by the compiler before the rebuild: the first
generated `Grind32p.v` referenced the front lemma
under its Phase 63 name (`TOP64_TO_TOP17` for
`TOP64_TO_TOP18`); the generator
(write_tail64c.py) was fixed and the file
regenerated — no statement was affected. With
these, the whole Phase 64 arithmetic compiles in
seconds per file; the only slow files are the
legacy-weight segment closures and Loop.v itself.

**Phase 65 (2026-11-29): the TOP18 state's nineteenth
descent mechanised as a fixed parse; TAIL2_END19
proved for 2439552176 ≤ j ≤ 7318656528 and reduced to
the TOP19-state core TAIL2_END20.** Phase 64 left
the core TAIL2_END19 — the TOP18 totality at
r18 = 2j, j ≥ 2439552176, where the GRIND19 pair
(r18 − 6, 2) at counter 2439552172 exceeds the
`CLEANG_even` floor r18 ≤ 4879104350 and the rounds
take the DIPDESC boundary a nineteenth time. Phase 65
traces that nineteenth descent in the new harness
`rocq/hsim65.py` (the RLE stepper first validated
by exact reproduction of the Phase 64 chains,
3089 steps at β = 2 and β = 3, of the Phase 63
chains, 25 steps at each β, of the Phase 62
chains, 758 steps at each β, and of the
Phase 59/60/61 chains — 12596 steps in total,
0 mismatches; the classified chains at
(2439552176, 2) and (2439552176, 3) are 25 steps each
to the era landing and identical modulo the β tail
over steps 1..23 (the front plus all 17 cascade
steps; the two closing steps are β-dependent by
design — TRANS2_1 then pop12 (β − 1)) — the parse is
(j, β)-uniform; the
TOP19 finals asserted verbatim at eight (j19, β)
points including the band edge j19 = 4879104353,
A = 9758208706 — seven walked primitively, the
band edge at classify granularity (see the fix-up
note); the twentieth fence — the GRIND20 state
and the DIPGRIND (4879104350, r19 − 9758208706)
landing — asserted at j19 = 4879104354 /
4879104355 / 6400000000 at classify granularity;
a primitive-step audit. NO span-sliced walk queues
were built this phase (the Phase 56/57/58 queues'
remainders are still open; the assembled evidence
is in `build-logs-65/hsim65-parts-summary.txt`. The
mechanisation below does not depend on those
queues: every CASCADE65 step statement was fixed
by the chains at β = 2 and β = 3 before generation,
and the files are kernel-verified) and finds the
nineteenth descent is again a **fixed parse,
uniform in (j, β)** — a **short** one this time
(17 steps, like CASCADE63; against CASCADE64's
3081):

- **TOP65_TO_TOP19**: TOP18's front (TUP +
  `hGRIND_even` 1219776084 + TUP2_1 + TDN + TUP —
  the Phase 64 front verbatim, reusing Grind32h's
  `S64h0` / `S64g1` / `S64g2`, Grind32a's
  `NUM64h` / `NUM64b` / `NUM64i'` and Grind32ab's
  `NUM64a`, plus the new `S65a1` and `S65f1`–`f3`)
  reaches GRIND19, and **DIPGRIND
  (2439552172, 2(j − 2439552175))** lands on the DIP19
  spine
  `HC [1714721272; 335853941; 68161605; 37351354;
  9823275; 5805225; 994087; 525874; 62734; 13141;
  6734; 532; 64; 5]
  0 3 2 ((1, 2)^2439552172 ++ W)`,
  W = ((2(j − 2439552175), 2) :: (1, 1) ::
  (1, 2)^(β − 1)).
- **CASCADE65** (a fixed parse of **17 steps**;
  every frame and counter a literal; stated for an
  **arbitrary tail w**): PX2A, PUSH, TDN, TUP,
  DIPGRIND, PX2A, hGRIND, POP, pop12, TUP,
  `hGRIND_even`, TUP2_1, TDN, TUP, `CLEANG_even`,
  TRANS2_1, pop12 — **the same label sequence as
  CASCADE63**; the frame **shrank to 12 blocks**
  (after Phase 59's 11 → 9 shrink, Phase 60's
  9 → 9 standstill, Phase 61's 9 → 13 growth,
  Phase 62's 13 → 13 standstill, Phase 63's
  13 → 12 shrink and Phase 64's 12 → 13 growth) —
  landing at the **TOP19 state**
  `HB [739869489; 373205295; 9823275; 5805225;
  994087; 525874; 62734; 13141; 6734; 532; 64; 5]
  3482565561 1 4879104351 W`.
- **TOP19 closes by the size of r19 = 2(j −
  2439552175)**: r19 = 2 (**TOP65_2**: TRANS2_1 +
  CASCADE_POPFIN, A = 4879104351 + β); r19 = 4
  (**TOP65_4**: TUP + `hGRIND_even` 2439552173 +
  TRANS2_2 + CASCADE_POPFIN, A = β + 2); r19 = 6
  (**TOP65_6**: TUP + `hGRIND_even` 2439552173 +
  TUP2_1 + TDN + TRANS2_1 + CASCADE_POPFIN,
  A = β + 4); and band 19, 8 ≤ r19 ≤ 9758208706
  (**TOP65_BAND**, r19 = 2j19, 4 ≤ j19 ≤
  (4879104351 + 2): TUP + `hGRIND_even` 2439552173 +
  TUP2_1 + TDN + TUP
  onto GRIND20, then `CLEANG_even` at counter
  4879104350 — the floor (r19 − 8)/2 + 1 ≤ 4879104350
  is exactly r19 ≤ 9758208706 — then TRANS2_1 +
  CASCADE_POPFIN, A = r19 + β − 2).
- **The twentieth fence**: at r19 ≥ 9758208708
  (j19 ≥ 4879104354; TOP18 parameter j ≥ 7318656529)
  the pair (r19 − 6, 2) at counter 4879104350 again
  exceeds the floor and the rounds take the
  DIPDESC boundary a twentieth time; hsim65.py
  asserts the GRIND20 state and the twentieth
  DIPGRIND landing there. The twentieth descent
  is again expected to be a new cascade with
  different constants — the bands remain finite
  parses, not a cycle induction (the Phase 38
  strategic verdict, holding).

It is smaller than TAIL2_END19 on every axis: one
pair at one fixed TOP19 state (one full cycle below
the TOP18 state), and only the range j ≥ 7318656529 in
TOP18 parameters — the whole range
2439552176 ≤ j ≤ 7318656528 is proved. The core's range
shrank from [2439552176, ∞) to [7318656529, ∞); the band
width grew again (2439552175 → 4879104353).
Stated plainly: **TAIL2_END19 does NOT fall outright
in Phase 65 — it is PROVED for
2439552176 ≤ j ≤ 7318656528 and reduced, above that, to
TAIL2_END20**: via **`TAIL2_END19_of65`** and
**`ESC_ERA_LAW_65`**, and Loop.v Part 4z's
**`ESC_ITER_BIG8_65` / `ESC_ITER_BIG8_65_step`**,
**H_LOOP's ESC side now rests on TAIL2_END20
alone**. The reduction chain CASCADE_LANDING →
CASCADE_STAGE4_BIG → CASCADE_STAGE4_TAIL →
TAIL2_BIG → TAIL2_END → TAIL2_END2 → TAIL2_END3 →
TAIL2_END4 → TAIL2_END5 → TAIL2_END6 → TAIL2_END7
→ TAIL2_END8 → TAIL2_END9 → TAIL2_END10 →
TAIL2_END11 → TAIL2_END12 → TAIL2_END13 →
TAIL2_END14 → TAIL2_END15 → TAIL2_END16 → TAIL2_END17
→ TAIL2_END18 → TAIL2_END19 → TAIL2_END20
is fully mechanised. No F-21: every Phase 65
closing statement was machine-tested before
mechanisation, and the fence statements (and the
band edge) were machine-tested at classify
granularity (see the fix-up note).

**Mechanised (new files Grind33.v, Grind33a.v,
Grind33ab.v, Grind33c1–c15.v, Grind33e1–e20.v,
Grind33g1–g2.v, Grind33h.v, Grind33j.v, Grind33l.v,
Grind33m.v, Grind33m1–m3.v, Grind33n.v,
Grind33o.v, Grind33p.v, Grind33rep.v, Grind33s.v —
52 files; Loop.v 2449 lines).**
`CASCADE65` (as the composition of the 4
sub-lemmas `CASCADE65a`–`CASCADE65d`),
`TOP65_TO_TOP19`, `TOP65_2`, `TOP65_4`, `TOP65_6`,
`TOP65_BAND`, the Definition `TAIL2_END20`,
`TAIL2_END19_of65`, `ESC_ERA_LAW_65`; Loop.v
Part 4z adds `ESC_ITER_BIG8_65` /
`ESC_ITER_BIG8_65_step`.
Full clean rebuild of all **478**
files passes (fresh copy `rebuild65/`; every file's
accepted build is untuned; all 478 .vo
byte-identical to the working tree); the Phase 65 files' own 7
audits
and Loop.v's 61 audits report "Closed under the
global context" (350 closed audits across
all 478 build logs, no Axioms sections); no
Admitted / Axiom / Parameter in the 95,271 lines
of .v sources. The checkpointed phase10
background run was not disturbed (read-only
checks only; its checkpoint/log timestamps
remain 2026-11-24), and neither were the Phase 56
slice queues; the Phase 58 queues were stopped
by hand for the Phase 65 compiles and the clean
rebuild — and relaunched after the rebuild
completed (driver log `phase58-work/queues-driver.log`; the
queues' checkpoints persist on disk, the same
stop-for-compiles pattern Phases 58-64 used).

**Phase 65 fix-up note.** The Phase 64 lessons
were applied from the start — CASCADE65 split
into 4 sub-lemmas, the numeral identities
factored into `NUM65X*`, the repeat-list
identities as `REP65`, the factored S-forms and
closed side goals through pre-proved lemmas
(`S65f1`–`f3` / `S65a1` / `S65g1` / `S65g2` /
`S65h0`), the TOP19 front reusing Grind32h's
`S64h0` / `S64g1` / `S64g2`, Grind32a's
`NUM64h` / `NUM64b` / `NUM64i'` and Grind32ab's
`NUM64a` verbatim, and the **Horner route**
throughout for the `Grind33c*` div/mod
certificates, the `NUM65X` identities, the `S65r`
singletons, the `P65` premises and the segment
files' `closearith` (the P-lemma `Nat.leb_le` +
`vm_compute` route of Phases 56–62 OOM-kills at
this phase's ~4.9 × 10^9 premise scale, as Phase
64 established at 2.4 × 10^9); `TOP65_BAND`'s bound is
stated as `j ≤ (4879104351 + 2)`, not the folded
numeral, keeping kernel conversions syntactic.
The phase's own walls were again memory, in
three places. First, the band
edge: the primitive walker from `TOP19(4879104353, 2)`
materialises the `SP(4879104350)` run as a
~4.9G-pair tuple list and OOM-kills in this cell;
the band-edge final was therefore verified at
classify granularity with the validated RLE
stepper — the walk TUP, `hGRIND_even` 2439552173,
TUP2_1, TDN, TUP, `CLEANG_even` 4879104349,
TRANS2_1, pop12 lands exactly on
`HB [4879104351; 3482565561; TOP19F] 9758208706 1 5 []`
— the same carry-over argument as the fence
(every classify step is a proved segment, so
occurrence carries over). The fence was verified
at classify granularity as in Phases 61–64; its
third test point is 6400000000, chosen outside
this phase's band (j19 ≤ 4879104353). Second — new
at this scale — a **kernel-conversion cliff**:
as generated, `Grind33n.v` / `Grind33o.v` /
`Grind33p.v` did not compile (coqc OOM-killed,
peak ~5.9 GB against the ~6.4 GB cell cap),
because five factored S-identities
(`NUM65b` / `NUM65e'` / `NUM65f'` / `NUM65i'` /
`NUM65j'` in `Grind33a.v`) were stated in
(V − 1) form, and the apply sites in
`Grind33m/n/o/p.v` then forced kernel conversions
of the shape `atom ≡ S (atom − 1)`: above
~3 × 10^9 the conversion of a subtraction against
a different literal materialises the value as a
unary chain and explodes (the same conversion at
Phase 64's 2.44 × 10^9 top value was still
instant). The wrap-up restated the five
identities in **atom form** — `S` applied to the
predecessor literal — with the matching
apply-site arguments in `Grind33m/n/o/p.v` and
`S65g2` in `Grind33h.v` restated likewise, so
every kernel conversion is syntactic; the
mathematical content of every statement is
unchanged and no harness-tested statement was
touched (the five NUM lemmas are internal
factored identities). Their proofs: `NUM65b` /
`NUM65e'` by `symmetry` + `reflexivity` (the
`S literal = literal` conversion direction is
cheap for their values; the `literal = S literal`
direction is not), `NUM65f'` / `NUM65i'` /
`NUM65j'` by the div/mod route with new Z
components in `Grind33a.v` — reflexivity-shaped
proofs are value-dependent here in a way that is
not a clean threshold (`S 4879104350 = 4879104351`
and `S 4879104351 = 4879104352` convert instantly,
`S 4879104349 = 4879104350` explodes), so the
boring route was taken wherever a cheap
conversion was not already demonstrated. Third,
Loop.v Part 4z as first patched stated
`ESC_ITER_BIG8_65` / `ESC_ITER_BIG8_65_step` in
an hsteps form over `R` / `Nat.Even R` / `1278 ≤ R`
and applied the run-form `ESC_ERA_LAW_65`
directly to it; it did not compile (unification
failure at the apply). The wrap-up restated the
pair in Part 4y's exact form (`M`, `616 ≤ M`,
`4 ≤ beta`, the `entry_sec` run form) with the
mirrored proof; the names, and their resting on
TAIL2_END20 alone, are unchanged. A few stale
header comments in `Grind33m/n/o.v` (r18 for r19)
and in `Grind33p.v`'s TAIL2_END20 comment block
(TOP18 for TOP19) were corrected at the same
time (comments only). With these, the whole
Phase 65 arithmetic compiles in seconds per file;
the only slow files are the legacy-weight segment
closures and Loop.v itself.

**Phase 66 (2026-11-29): the TOP19 state's twentieth
descent mechanised as a fixed parse; TAIL2_END20
proved for 4879104354 ≤ j ≤ 16640139642 and reduced to
the TOP20-state core TAIL2_END21.** Phase 65 left
the core TAIL2_END20 — the TOP19 totality at
r19 = 2j, j ≥ 4879104354, where the GRIND20 pair
(r19 − 6, 2) at counter 4879104350 exceeds the
`CLEANG_even` floor r19 ≤ 9758208706 and the rounds
take the DIPDESC boundary a twentieth time. Phase 66
traces that twentieth descent in the new harness
`rocq/hsim66.py` (the RLE stepper first validated
by exact reproduction of the Phase 65 chains,
25 steps at β = 2 and β = 3, of the Phase 64
chains, 3089 steps at each β, of the Phase 63
chains, 25 steps at each β, of the Phase 62
chains, 758 steps at each β, and of the
Phase 59/60/61 chains — 12646 steps in total,
0 mismatches; the classified chains at
(4879104354, 2) and (4879104354, 3) are 2547 steps each
to the era landing and identical modulo the β tail
over steps 1..2545 (the front plus all 2539 cascade
steps; the two closing steps are β-dependent by
design — TRANS2_1 then pop12 (β − 1)) — the parse is
(j, β)-uniform; the
TOP20 finals asserted verbatim at eight (j20, β)
points including the band edge j20 = 11761035289,
A = 23522070578 — seven walked primitively, the
band edge at classify granularity (see the fix-up
note); the twenty-first fence — the GRIND21 state
and the DIPGRIND (11761035286, r20 − 23522070578)
landing — asserted at j20 = 11761035290 /
11761035291 / 16000000000 at classify granularity;
a primitive-step audit. NO span-sliced walk queues
were built this phase (the Phase 56/57/58 queues'
remainders are still open; the assembled evidence
is in `build-logs-66/hsim66-parts-summary.txt`. The
mechanisation below does not depend on those
queues: every CASCADE66 step statement was fixed
by the chains at β = 2 and β = 3 before generation,
and the files are kernel-verified) and finds the
twentieth descent is again a **fixed parse,
uniform in (j, β)** — a **long** one this time
(2539 steps, against CASCADE65's 17; cf.
CASCADE64's 3081):

- **TOP66_TO_TOP20**: TOP19's front (TUP +
  `hGRIND_even` 2439552173 + TUP2_1 + TDN + TUP —
  the Phase 65 front verbatim, reusing Grind33h's
  `S65h0` / `S65g1` / `S65g2`, Grind33a's
  `NUM65h` / `NUM65b` / `NUM65i'` and Grind33ab's
  `NUM65a`, plus the new `S66a1` and `S66f1`–`f3`)
  reaches GRIND20, and **DIPGRIND
  (4879104350, 2(j − 4879104353))** lands on the DIP20
  spine
  `HC [3482565561; 739869489; 373205295; 9823275;
  5805225; 994087; 525874; 62734; 13141; 6734; 532;
  64; 5]
  0 3 2 ((1, 2)^4879104350 ++ W)`,
  W = ((2(j − 4879104353), 2) :: (1, 1) ::
  (1, 2)^(β − 1)).
- **CASCADE66** (a fixed parse of **2539 steps**;
  every frame and counter a literal; stated for an
  **arbitrary tail w**): dominated by sTUP (572),
  TDN (372), DIPGRIND (252), TUP2_1 (202),
  `hGRIND_even` (159), PUSH (142), PX2A (102),
  POP (100) and pop12 (~290 in many sizes), with
  PUSHX (59), TRANS2_1 (57), CLEANG_odd (42),
  CLEANG_even (41), PX2Bgen (35), PX2B0 (34),
  PX2A0 (22) and hGRIND (10) making up the rest;
  the frame **grew to 16 blocks** (after Phase 59's
  11 → 9 shrink, Phase 60's 9 → 9 standstill,
  Phase 61's 9 → 13 growth, Phase 62's 13 → 13
  standstill, Phase 63's 13 → 12 shrink,
  Phase 64's 12 → 13 growth and Phase 65's
  13 → 12 shrink) — landing at the **TOP20 state**
  `HB [842830717; 63025383; 11807027; 7507436;
  852443; 349099; 218947; 24705; 16550; 2582; 921;
  608; 83; 33; 19; 0]
  6562513644 1 11761035287 W` (note the trailing
  0 block).
- **TOP20 closes by the size of r20 = 2(j −
  4879104353)**: r20 = 2 (**TOP66_2**: TRANS2_1 +
  CASCADE_POPFIN, A = 11761035287 + β); r20 = 4
  (**TOP66_4**: TUP + `hGRIND_even` 5880517641 +
  TRANS2_2 + CASCADE_POPFIN, A = β + 2); r20 = 6
  (**TOP66_6**: TUP + `hGRIND_even` 5880517641 +
  TUP2_1 + TDN + TRANS2_1 + CASCADE_POPFIN,
  A = β + 4); and band 20, 8 ≤ r20 ≤ 23522070578
  (**TOP66_BAND**, r20 = 2j20, 4 ≤ j20 ≤
  (11761035287 + 2): TUP + `hGRIND_even` 5880517641 +
  TUP2_1 + TDN + TUP
  onto GRIND21, then `CLEANG_even` at counter
  11761035286 — the floor (r20 − 8)/2 + 1 ≤ 11761035286
  is exactly r20 ≤ 23522070578 — then TRANS2_1 +
  CASCADE_POPFIN, A = r20 + β − 2).
- **The twenty-first fence**: at r20 ≥ 23522070580
  (j20 ≥ 11761035290; TOP19 parameter j ≥ 16640139643)
  the pair (r20 − 6, 2) at counter 11761035286 again
  exceeds the floor and the rounds take the
  DIPDESC boundary a twenty-first time; hsim66.py
  asserts the GRIND21 state and the twenty-first
  DIPGRIND landing there. The twenty-first descent
  is again expected to be a new cascade with
  different constants — the bands remain finite
  parses, not a cycle induction (the Phase 38
  strategic verdict, holding).

It is smaller than TAIL2_END20 on every axis: one
pair at one fixed TOP20 state (one full cycle below
the TOP19 state), and only the range j ≥ 16640139643 in
TOP19 parameters — the whole range
4879104354 ≤ j ≤ 16640139642 is proved. The core's range
shrank from [4879104354, ∞) to [16640139643, ∞); the band
width grew again (4879104353 → 11761035289).
Stated plainly: **TAIL2_END20 does NOT fall outright
in Phase 66 — it is PROVED for
4879104354 ≤ j ≤ 16640139642 and reduced, above that, to
TAIL2_END21**: via **`TAIL2_END20_of66`** and
**`ESC_ERA_LAW_66`**, and Loop.v Part 4aa's
**`ESC_ITER_BIG8_66` / `ESC_ITER_BIG8_66_step`**,
**H_LOOP's ESC side now rests on TAIL2_END21
alone**. The reduction chain CASCADE_LANDING →
CASCADE_STAGE4_BIG → CASCADE_STAGE4_TAIL →
TAIL2_BIG → TAIL2_END → TAIL2_END2 → TAIL2_END3 →
TAIL2_END4 → TAIL2_END5 → TAIL2_END6 → TAIL2_END7
→ TAIL2_END8 → TAIL2_END9 → TAIL2_END10 →
TAIL2_END11 → TAIL2_END12 → TAIL2_END13 →
TAIL2_END14 → TAIL2_END15 → TAIL2_END16 → TAIL2_END17
→ TAIL2_END18 → TAIL2_END19 → TAIL2_END20 → TAIL2_END21
is fully mechanised. No F-22: every Phase 66
closing statement was machine-tested before
mechanisation, and the fence statements (and the
band edge) were machine-tested at classify
granularity (see the fix-up note).

**Mechanised (new files Grind34.v, Grind34a.v,
Grind34ab.v, Grind34c1–c15.v, Grind34e1–e42.v,
Grind34g1–g51.v, Grind34h.v, Grind34j.v, Grind34l.v,
Grind34m.v, Grind34m1–m6.v, Grind34n.v,
Grind34o.v, Grind34p.v, Grind34rep.v, Grind34s.v —
126 files; Loop.v 2512 lines).**
`CASCADE66` (as the composition of the 88
sub-lemmas `CASCADE66a`–`CASCADE66cj`),
`TOP66_TO_TOP20`, `TOP66_2`, `TOP66_4`, `TOP66_6`,
`TOP66_BAND`, the Definition `TAIL2_END21`,
`TAIL2_END20_of66`, `ESC_ERA_LAW_66`; Loop.v
Part 4aa adds `ESC_ITER_BIG8_66` /
`ESC_ITER_BIG8_66_step`.
Full clean rebuild of all **604**
files passes (fresh copy `rebuild66/`; every file's
accepted build is untuned; all 604 .vo
byte-identical to the working tree); the Phase 66 files' own 7
audits
and Loop.v's 61 audits report "Closed under the
global context" (357 closed audits across
all 604 build logs, no Axioms sections); no
Admitted / Axiom / Parameter in the 115,339 lines
of .v sources. The checkpointed phase10
background run was not disturbed (read-only
checks only; its checkpoint/log timestamps
remain 2026-11-24), and neither were the Phase 56
slice queues; the Phase 58 queues were stopped
by hand for the Phase 66 compiles and the clean
rebuild — and relaunched after the rebuild
completed (driver log `phase58-work/queues-driver.log`; the
queues' checkpoints persist on disk, the same
stop-for-compiles pattern Phases 58-65 used).

**Phase 66 fix-up note.** The Phase 65 lessons
were applied from the start — CASCADE66 split
into 88 sub-lemmas, the numeral identities
factored into `NUM66X*`, the repeat-list
identities as `REP66`, the factored S-forms and
closed side goals through pre-proved lemmas
(`S66f1`–`f3` / `S66a1` / `S66g1` / `S66g2` /
`S66h0`), the TOP20 front reusing Grind33h's
`S65h0` / `S65g1` / `S65g2`, Grind33a's
`NUM65h` / `NUM65b` / `NUM65i'` and Grind33ab's
`NUM65a` verbatim, every S-identity stated in
**atom form** from the start (the five
`NUM66b` / `NUM66e'` / `NUM66f'` / `NUM66i'` /
`NUM66j'` among them), and the **Horner route**
throughout for the `Grind34c*` div/mod
certificates, the `NUM66X` identities, the `S66r`
singletons, the `P66` premises and the segment
files' `closearith`; `TOP66_BAND`'s bound is
stated as `j ≤ (11761035287 + 2)`, not the folded
numeral, keeping kernel conversions syntactic.
One application site needed the atom-form
treatment beyond the identity statements
themselves: the front's TUP2_1 step. Phase 65's
`TOP65_TO_TOP19` passed the argument
(2439552172 − 1) to `sTUP2_1` against the
(V − 1)-form identities of its day; at Phase 66's
4.88 × 10^9 scale the same script shape would
have forced the fatal `atom − 1` conversion
against the atom-form `NUM65i'`, so
`TOP66_TO_TOP20` passes the predecessor literal
4879104349 — exactly the pattern `TOP65_6` already
used for its closing — and every conversion stays
syntactic. With the lessons applied up front, the
working-tree compile passed on the first attempt:
**no wrap-up repairs were needed this phase**
(Loop.v Part 4aa was likewise written directly in
Part 4z's final form — `M`, `616 ≤ M`, `4 ≤ beta`,
the `entry_sec` run form). The phase's
granularity deviations are the standing ones,
stated plainly: the band
edge: the primitive walker from `TOP20(11761035289, 2)`
materialises the `SP(11761035286)` run as a
~11.8G-pair tuple list and OOM-kills in this cell;
the band-edge final was therefore verified at
classify granularity with the validated RLE
stepper — the walk TUP, `hGRIND_even` 5880517641,
TUP2_1, TDN, TUP, `CLEANG_even` 11761035285,
TRANS2_1, pop12 lands exactly on
`HB [11761035287; 6562513644; TOP20F] 23522070578 1 5 []`
— the same carry-over argument as the fence
(every classify step is a proved segment, so
occurrence carries over). The fence was verified
at classify granularity as in Phases 61–65; its
third test point is 16000000000, chosen outside
this phase's band (j20 ≤ 11761035289).


**Phase 67 (2026-11-29): the TOP20 state's twenty-first
descent mechanised as a fixed parse; TAIL2_END21
proved for 11761035290 ≤ j ≤ 35283105870 and reduced to
the TOP21-state core TAIL2_END22.** Phase 66 left
the core TAIL2_END21 — the TOP20 totality at
r20 = 2j, j ≥ 11761035290, where the GRIND21 pair
(r20 − 6, 2) at counter 11761035286 exceeds the
`CLEANG_even` floor r20 ≤ 23522070578 and the rounds
take the DIPDESC boundary a twenty-first time. Phase 67
traces that twenty-first descent in the new harness
`rocq/hsim67.py` (the RLE stepper first validated
by exact reproduction of the Phase 66 chains,
2547 steps at β = 2 and β = 3, of the Phase 65
chains, 25 steps at each β, of the Phase 64
chains, 3089 steps at each β, of the Phase 63
chains, 25 steps at each β, of the Phase 62
chains, 758 steps at each β, and of the
Phase 59/60/61 chains — 17740 steps in total,
0 mismatches; the classified chains at
(11761035290, 2) and (11761035290, 3) are 3749 steps each
to the era landing and identical modulo the β tail
over steps 1..3747 (the front plus all 3741 cascade
steps; the two closing steps are β-dependent by
design — TRANS2_1 then pop12 (β − 1)) — the parse is
(j, β)-uniform; the
TOP21 finals asserted verbatim at seven (j21, β)
points — all seven walked primitively; the
band edge j21 = 23522070581,
A = 47044141162 at classify granularity (see the fix-up
note); the twenty-second fence — the GRIND22 state
and the DIPGRIND (23522070578, r21 − 47044141162)
landing — asserted at j21 = 23522070582 /
23522070583 / 32000000000 at classify granularity;
a primitive-step audit. NO span-sliced walk queues
were built this phase (the Phase 56/57/58 queues'
remainders are still open; the assembled evidence
is in `build-logs-67/hsim67-parts-summary.txt`. The
mechanisation below does not depend on those
queues: every CASCADE67 step statement was fixed
by the chains at β = 2 and β = 3 before generation,
and the files are kernel-verified) and finds the
twenty-first descent is again a **fixed parse,
uniform in (j, β)** — a **long** one again
(3741 steps, against CASCADE66's 2539; cf.
CASCADE64's 3081):

- **TOP67_TO_TOP21**: TOP20's front (TUP +
  `hGRIND_even` 5880517641 + TUP2_1 + TDN + TUP —
  the Phase 66 front verbatim, reusing Grind34h's
  `S66h0` / `S66g1` / `S66g2`, Grind34a's
  `NUM66h` / `NUM66b` / `NUM66i'` and Grind34ab's
  `NUM66a`, plus the new `S67a1` and `S67f1`–`f3`)
  reaches GRIND21, and **DIPGRIND
  (11761035286, 2(j − 11761035289))** lands on the DIP21
  spine
  `HC [6562513644; 842830717; 63025383; 11807027;
  7507436; 852443; 349099; 218947; 24705; 16550; 2582;
  921; 608; 83; 33; 19; 0]
  0 3 2 ((1, 2)^11761035286 ++ W)`,
  W = ((2(j − 11761035289), 2) :: (1, 1) ::
  (1, 2)^(β − 1)).
- **CASCADE67** (a fixed parse of **3741 steps**;
  every frame and counter a literal; stated for an
  **arbitrary tail w**): dominated by sTUP (844),
  TDN (541), pop12 (487), DIPGRIND (366),
  TUP2_1 (297), `hGRIND_even` (239), PUSH (204),
  PX2A (161) and POP (142), with TRANS2_1 (95),
  PUSHX (80), CLEANG_even (71), CLEANG_odd (63),
  PX2B0 (47), PX2Bgen (46), PX2A0 (33), hGRIND (22)
  and TRANS2_2 (3) making up the rest;
  the frame **shrank to 13 blocks** (after Phase 59's
  11 → 9 shrink, Phase 60's 9 → 9 standstill,
  Phase 61's 9 → 13 growth, Phase 62's 13 → 13
  standstill, Phase 63's 13 → 12 shrink,
  Phase 64's 12 → 13 growth, Phase 65's
  13 → 12 shrink and Phase 66's 12 → 16 growth) — landing at the **TOP21 state**
  `HB [3801089625; 2024837306; 194603524; 34706888;
  5914039; 766483; 450144; 65401; 9011; 1391; 225;
  48; 5]
  13187741965 1 23522070579 W`.
- **TOP21 closes by the size of r21 = 2(j −
  11761035289)**: r21 = 2 (**TOP67_2**: TRANS2_1 +
  CASCADE_POPFIN, A = 23522070579 + β); r21 = 4
  (**TOP67_4**: TUP + `hGRIND_even` 11761035287 +
  TRANS2_2 + CASCADE_POPFIN, A = β + 2); r21 = 6
  (**TOP67_6**: TUP + `hGRIND_even` 11761035287 +
  TUP2_1 + TDN + TRANS2_1 + CASCADE_POPFIN,
  A = β + 4); and band 21, 8 ≤ r21 ≤ 47044141162
  (**TOP67_BAND**, r21 = 2j21, 4 ≤ j21 ≤
  (23522070579 + 2): TUP + `hGRIND_even` 11761035287 +
  TUP2_1 + TDN + TUP
  onto GRIND22, then `CLEANG_even` at counter
  23522070578 — the floor (r21 − 8)/2 + 1 ≤ 23522070578
  is exactly r21 ≤ 47044141162 — then TRANS2_1 +
  CASCADE_POPFIN, A = r21 + β − 2).
- **The twenty-second fence**: at r21 ≥ 47044141164
  (j21 ≥ 23522070582; TOP20 parameter j ≥ 35283105871)
  the pair (r21 − 6, 2) at counter 23522070578 again
  exceeds the floor and the rounds take the
  DIPDESC boundary a twenty-second time; hsim67.py
  asserts the GRIND22 state and the twenty-second
  DIPGRIND landing there. The twenty-second descent
  is again expected to be a new cascade with
  different constants — the bands remain finite
  parses, not a cycle induction (the Phase 38
  strategic verdict, holding).

It is smaller than TAIL2_END21 on every axis: one
pair at one fixed TOP21 state (one full cycle below
the TOP20 state), and only the range j ≥ 35283105871 in
TOP20 parameters — the whole range
11761035290 ≤ j ≤ 35283105870 is proved. The core's range
shrank from [11761035290, ∞) to [35283105871, ∞); the band
width grew again (11761035289 → 23522070581).
Stated plainly: **TAIL2_END21 does NOT fall outright
in Phase 67 — it is PROVED for
11761035290 ≤ j ≤ 35283105870 and reduced, above that, to
TAIL2_END22**: via **`TAIL2_END21_of67`** and
**`ESC_ERA_LAW_67`**, and Loop.v Part 4ab's
**`ESC_ITER_BIG8_67` / `ESC_ITER_BIG8_67_step`**,
**H_LOOP's ESC side now rests on TAIL2_END22
alone**. The reduction chain CASCADE_LANDING →
CASCADE_STAGE4_BIG → CASCADE_STAGE4_TAIL →
TAIL2_BIG → TAIL2_END → TAIL2_END2 → TAIL2_END3 →
TAIL2_END4 → TAIL2_END5 → TAIL2_END6 → TAIL2_END7
→ TAIL2_END8 → TAIL2_END9 → TAIL2_END10 →
TAIL2_END11 → TAIL2_END12 → TAIL2_END13 →
TAIL2_END14 → TAIL2_END15 → TAIL2_END16 → TAIL2_END17
→ TAIL2_END18 → TAIL2_END19 → TAIL2_END20 → TAIL2_END21
→ TAIL2_END22
is fully mechanised. No F-22: every Phase 67
closing statement was machine-tested before
mechanisation, and the fence statements (and the
band edge) were machine-tested at classify
granularity (see the fix-up note).

**Mechanised (new files Grind35.v, Grind35a.v,
Grind35ab.v, Grind35c1–c15.v, Grind35e1–e75.v,
Grind35g1–g91.v, Grind35h.v, Grind35j.v, Grind35l.v,
Grind35m.v, Grind35m1–m11.v, Grind35n.v,
Grind35o.v, Grind35p.v, Grind35rep.v, Grind35s.v —
204 files; Loop.v 2576 lines).**
`CASCADE67` (as the composition of the 140
sub-lemmas `CASCADE67a`–`CASCADE67ej`),
`TOP67_TO_TOP21`, `TOP67_2`, `TOP67_4`, `TOP67_6`,
`TOP67_BAND`, the Definition `TAIL2_END22`,
`TAIL2_END21_of67`, `ESC_ERA_LAW_67`; Loop.v
Part 4ab adds `ESC_ITER_BIG8_67` /
`ESC_ITER_BIG8_67_step`.
Full clean rebuild of all **808**
files passes (fresh copy `rebuild67/`; every file's
accepted build is untuned; all 808 .vo
byte-identical to the working tree); the Phase 67 files' own 7
audits
and Loop.v's 61 audits report "Closed under the
global context" (364 closed audits across
all 808 build logs, no Axioms sections); no
Admitted / Axiom / Parameter in the 145,811 lines
of .v sources. The checkpointed phase10
background run was not disturbed (read-only
checks only; its checkpoint/log timestamps
remain 2026-11-24), and neither were the Phase 56
slice queues; the Phase 58 queues were stopped
by hand for the Phase 67 compiles and the clean
rebuild — and relaunched after the rebuild
completed (driver log `phase58-work/queues-driver.log`; the
queues' checkpoints persist on disk, the same
stop-for-compiles pattern Phases 58-66 used).

**Phase 67 fix-up note.** The Phase 66 lessons
were applied from the start — CASCADE67 split
into 140 sub-lemmas, the numeral identities
factored into `NUM67X*`, the repeat-list
identities as `REP67`, the factored S-forms and
closed side goals through pre-proved lemmas
(`S67f1`–`f3` / `S67a1` / `S67g1` / `S67g2` /
`S67h0`), the TOP21 front reusing Grind34h's
`S66h0` / `S66g1` / `S66g2`, Grind34a's
`NUM66h` / `NUM66b` / `NUM66i'` and Grind34ab's
`NUM66a` verbatim, every S-identity stated in
**atom form** from the start (the five
`NUM67b` / `NUM67e'` / `NUM67f'` / `NUM67i'` /
`NUM67j'` among them), and the **Horner route**
throughout for the `Grind35c*` div/mod
certificates, the `NUM67X` identities, the `S67r`
singletons, the `P67` premises and the segment
files' `closearith`; `TOP67_BAND`'s bound is
stated as `j ≤ (23522070579 + 2)`, not the folded
numeral, keeping kernel conversions syntactic.
The front's TUP2_1 step passes the predecessor
literal 11761035285 — exactly the pattern
`TOP66_TO_TOP20` used — and every conversion stays
syntactic. Two slips in the generated text were
caught at the first working-tree compile and
fixed before the clean rebuild (neither touches
any statement): `write_tail67c.py` initially
missed the `_TO_TOP20 → _TO_TOP21` rename, so the
first generated `Grind35p.v` referenced the
nonexistent `TOP67_TO_TOP20` (one-line generator
fix, regenerated, compiled); and Loop.v
Part 4ab was first inserted in an outdated
statement form and replaced by
`phase67-work/fix_loop67.py` with Part 4aa's
exact form — `M`, `616 ≤ M`, `4 ≤ beta`, the
`entry_sec` run form — before the rebuild. The phase's
granularity deviations are the standing ones,
stated plainly: the band
edge: the primitive walker from `TOP21(23522070581, 2)`
materialises the `SP(23522070578)` run as a
~23.5G-pair tuple list and OOM-kills in this cell;
the band-edge final was therefore verified at
classify granularity with the validated RLE
stepper — the walk TUP, `hGRIND_even` 11761035287,
TUP2_1, TDN, TUP, `CLEANG_even` 23522070577,
TRANS2_1, pop12 lands exactly on
`HB [23522070579; 13187741965; TOP21F] 47044141162 1 5 []`
— the same carry-over argument as the fence
(every classify step is a proved segment, so
occurrence carries over). The fence was verified
at classify granularity as in Phases 61–66; its
third test point is 32000000000, chosen outside
this phase's band (j21 ≤ 23522070581).

**Phase 68 (2026-11-29): the TOP21 state's twenty-second
descent mechanised as a fixed parse; TAIL2_END22
proved for 23522070582 ≤ j ≤ 76151774458 and reduced to
the TOP22-state core TAIL2_END23.** Phase 67 left
the core TAIL2_END22 — the TOP21 totality at
r21 = 2j, j ≥ 23522070582, where the GRIND22 pair
(r21 − 6, 2) at counter 23522070578 exceeds the
`CLEANG_even` floor r21 ≤ 47044141162 and the rounds
take the DIPDESC boundary a twenty-second time. Phase 68
traces that twenty-second descent in the new harness
`rocq/hsim68.py` (the RLE stepper first validated
by exact reproduction of the Phase 67 chains,
3749 steps at β = 2 and β = 3, of the Phase 66
chains, 2547 steps at each β, of the Phase 65
chains, 25 steps at each β, of the Phase 64
chains, 3089 steps at each β, of the Phase 63
chains, 25 steps at each β, of the Phase 62
chains, 758 steps at each β, and of the
Phase 59/60/61 chains — 25238 steps in total,
0 mismatches; the classified chains at
(23522070582, 2) and (23522070582, 3) are 3566 steps each
to the era landing and identical modulo the β tail
over steps 1..3564 (the front plus all 3558 cascade
steps; the two closing steps are β-dependent by
design — TRANS2_1 then pop12 (β − 1)) — the parse is
(j, β)-uniform; the
TOP22 finals asserted verbatim at seven (j22, β)
points — all seven walked primitively; the
band edge j22 = 52629703877,
A = 105259407754 at classify granularity (see the fix-up
note); the twenty-third fence — the GRIND23 state
and the DIPGRIND (52629703874, r22 − 105259407754)
landing — asserted at j22 = 52629703878 /
52629703879 / 157889111631 at classify granularity;
a primitive-step audit. NO span-sliced walk queues
were built this phase (the Phase 56/57/58 queues'
remainders are still open; the assembled evidence
is in `build-logs-68/hsim68-parts-summary.txt`. The
mechanisation below does not depend on those
queues: every CASCADE68 step statement was fixed
by the chains at β = 2 and β = 3 before generation,
and the files are kernel-verified) and finds the
twenty-second descent is again a **fixed parse,
uniform in (j, β)** — a **long** one again
(3558 steps, against CASCADE67's 3741; cf.
CASCADE64's 3081):

- **TOP68_TO_TOP22**: TOP21's front (TUP +
  `hGRIND_even` 11761035287 + TUP2_1 + TDN + TUP —
  the Phase 67 front verbatim, reusing Grind35h's
  `S67h0` / `S67g1` / `S67g2`, Grind35a's
  `NUM67h` / `NUM67b` / `NUM67i'` and Grind35ab's
  `NUM67a`, plus the new `S68a1` and `S68f1`–`f3`)
  reaches GRIND22, and **DIPGRIND
  (23522070578, 2(j − 23522070581))** lands on the DIP22
  spine
  `HC [13187741965; 3801089625; 2024837306; 194603524;
  34706888; 5914039; 766483; 450144; 65401; 9011; 1391;
  225; 48; 5]
  0 3 2 ((1, 2)^23522070578 ++ W)`,
  W = ((2(j − 23522070581), 2) :: (1, 1) ::
  (1, 2)^(β − 1)).
- **CASCADE68** (a fixed parse of **3558 steps**;
  every frame and counter a literal; stated for an
  **arbitrary tail w**): dominated by sTUP (805),
  TDN (511), pop12 (466), DIPGRIND (352),
  TUP2_1 (283), `hGRIND_even` (224), PUSH (190),
  PX2A (148) and POP (136), with TRANS2_1 (86),
  PUSHX (78), CLEANG_even (64), CLEANG_odd (62),
  PX2Bgen (51), PX2B0 (50), PX2A0 (26), hGRIND (23)
  and TRANS2_2 (3) making up the rest;
  the frame **grew to 17 blocks** (after Phase 59's
  11 → 9 shrink, Phase 60's 9 → 9 standstill,
  Phase 61's 9 → 13 growth, Phase 62's 13 → 13
  standstill, Phase 63's 13 → 12 shrink,
  Phase 64's 12 → 13 growth, Phase 65's
  13 → 12 shrink, Phase 66's 12 → 16 growth and
  Phase 67's 16 → 13 shrink) — landing at the **TOP22 state**
  `HB [4658305774; 799795985; 506611408; 65147335;
  18363891; 10856905; 1852879; 1143805; 224399; 127988;
  12326; 1234; 407; 257; 35; 20; 0]
  31124249834 1 52629703875 W`.
- **TOP22 closes by the size of r22 = 2(j −
  23522070581)**: r22 = 2 (**TOP68_2**: TRANS2_1 +
  CASCADE_POPFIN, A = 52629703875 + β); r22 = 4
  (**TOP68_4**: TUP + `hGRIND_even` 26314851935 +
  TRANS2_2 + CASCADE_POPFIN, A = β + 2); r22 = 6
  (**TOP68_6**: TUP + `hGRIND_even` 26314851935 +
  TUP2_1 + TDN + TRANS2_1 + CASCADE_POPFIN,
  A = β + 4); and band 22, 8 ≤ r22 ≤ 105259407754
  (**TOP68_BAND**, r22 = 2j22, 4 ≤ j22 ≤
  (52629703875 + 2): TUP + `hGRIND_even` 26314851935 +
  TUP2_1 + TDN + TUP
  onto GRIND23, then `CLEANG_even` at counter
  52629703874 — the floor (r22 − 8)/2 + 1 ≤ 52629703874
  is exactly r22 ≤ 105259407754 — then TRANS2_1 +
  CASCADE_POPFIN, A = r22 + β − 2).
- **The twenty-third fence**: at r22 ≥ 105259407756
  (j22 ≥ 52629703878; TOP21 parameter j ≥ 76151774459)
  the pair (r22 − 6, 2) at counter 52629703874 again
  exceeds the floor and the rounds take the
  DIPDESC boundary a twenty-third time; hsim68.py
  asserts the GRIND23 state and the twenty-third
  DIPGRIND landing there. The twenty-third descent
  is again expected to be a new cascade with
  different constants — the bands remain finite
  parses, not a cycle induction (the Phase 38
  strategic verdict, holding).

It is smaller than TAIL2_END22 on every axis: one
pair at one fixed TOP22 state (one full cycle below
the TOP21 state), and only the range j ≥ 76151774459 in
TOP21 parameters — the whole range
23522070582 ≤ j ≤ 76151774458 is proved. The core's range
shrank from [23522070582, ∞) to [76151774459, ∞); the band
width grew again (23522070581 → 52629703877).
Stated plainly: **TAIL2_END22 does NOT fall outright
in Phase 68 — it is PROVED for
23522070582 ≤ j ≤ 76151774458 and reduced, above that, to
TAIL2_END23**: via **`TAIL2_END22_of68`** and
**`ESC_ERA_LAW_68`**, and Loop.v Part 4ac's
**`ESC_ITER_BIG8_68` / `ESC_ITER_BIG8_68_step`**,
**H_LOOP's ESC side now rests on TAIL2_END23
alone**. The reduction chain CASCADE_LANDING →
CASCADE_STAGE4_BIG → CASCADE_STAGE4_TAIL →
TAIL2_BIG → TAIL2_END → TAIL2_END2 → TAIL2_END3 →
TAIL2_END4 → TAIL2_END5 → TAIL2_END6 → TAIL2_END7
→ TAIL2_END8 → TAIL2_END9 → TAIL2_END10 →
TAIL2_END11 → TAIL2_END12 → TAIL2_END13 →
TAIL2_END14 → TAIL2_END15 → TAIL2_END16 → TAIL2_END17
→ TAIL2_END18 → TAIL2_END19 → TAIL2_END20 → TAIL2_END21
→ TAIL2_END22 → TAIL2_END23
is fully mechanised. No F-23: every Phase 68
closing statement was machine-tested before
mechanisation, and the fence statements (and the
band edge) were machine-tested at classify
granularity (see the fix-up note).

**Mechanised (new files Grind36.v, Grind36a.v,
Grind36ab.v, Grind36c1–c15.v, Grind36e1–e62.v,
Grind36g1–g72.v, Grind36h.v, Grind36j.v, Grind36l.v,
Grind36m.v, Grind36m1–m11.v, Grind36n.v,
Grind36o.v, Grind36p.v, Grind36rep.v, Grind36s.v —
172 files; Loop.v 2639 lines).**
`CASCADE68` (as the composition of the 121
sub-lemmas `CASCADE68a`–`CASCADE68dq`),
`TOP68_TO_TOP22`, `TOP68_2`, `TOP68_4`, `TOP68_6`,
`TOP68_BAND`, the Definition `TAIL2_END23`,
`TAIL2_END22_of68`, `ESC_ERA_LAW_68`; Loop.v
Part 4ac adds `ESC_ITER_BIG8_68` /
`ESC_ITER_BIG8_68_step`.
Full clean rebuild of all **980**
files passes (fresh copy `rebuild68/`; every file's
accepted build is untuned; all 980 .vo
byte-identical to the working tree); the Phase 68 files' own 7
audits
and Loop.v's 61 audits report "Closed under the
global context" (371 closed audits across
all 980 build logs, no Axioms sections); no
Admitted / Axiom / Parameter in the 173,572 lines
of .v sources. The checkpointed phase10
background run was not disturbed (read-only
checks only; its checkpoint/log timestamps
remain 2026-11-24), and neither were the Phase 56
slice queues; the Phase 58 queues were stopped
by hand for the Phase 68 compiles and the clean
rebuild — and relaunched after the rebuild
completed (driver log `phase58-work/queues-driver.log`; the
queues' checkpoints persist on disk, the same
stop-for-compiles pattern Phases 58-67 used).

**Phase 68 fix-up note.** The Phase 67 lessons
were applied from the start — CASCADE68 split
into 121 sub-lemmas, the numeral identities
factored into `NUM68X*`, the repeat-list
identities as `REP68`, the factored S-forms and
closed side goals through pre-proved lemmas
(`S68f1`–`f3` / `S68a1` / `S68g1` / `S68g2` /
`S68h0`), the TOP22 front reusing Grind35h's
`S67h0` / `S67g1` / `S67g2`, Grind35a's
`NUM67h` / `NUM67b` / `NUM67i'` and Grind35ab's
`NUM67a` verbatim, every S-identity stated in
**atom form** from the start (the five
`NUM68b` / `NUM68e'` / `NUM68f'` / `NUM68i'` /
`NUM68j'` among them), and the **Horner route**
throughout for the `Grind36c*` div/mod
certificates, the `NUM68X` identities, the `S68r`
singletons, the `P68` premises and the segment
files' `closearith`; `TOP68_BAND`'s bound is
stated as `j ≤ (52629703875 + 2)`, not the folded
numeral, keeping kernel conversions syntactic.
The front's TUP2_1 step passes the predecessor
literal 23522070577 — exactly the pattern
`TOP67_TO_TOP21` used — and every conversion stays
syntactic. One slip in the generated text was
caught at the first working-tree compile and
fixed before the clean rebuild — the phase's only
statement-level slip, recorded in full: the
TOP-front template in `write_tail67b.py` carries
the bound literal `11761035290` twice outside the
token system (the front lemma's statement and the
`S68f1` assert `OFF = 11761035290 - 1`), and the
first adaptation of the writer missed both, so
the first generated `Grind36l.v` stated the stale
bound `11761035290 ≤ j` and asserted the false
identity `23522070581 = 11761035290 - 1`.  The
false identity forced the kernel to evaluate the
subtraction on abstract atoms (the Phase 65
cliff) and coqc was OOM-killed twice with no
error message before the cause was read off the
generated text.  Fixed by a blanket literal pair
in the generator (`11761035290 → 23522070582`);
the regenerated `Grind36l.v` (statement:
`23522070582 ≤ j`, exactly the TAIL2_END22 range)
compiled in ~29 s.  `patch_loop68.py` was
written directly in Part 4ab's exact `entry_sec`
form, so no Loop.v fix-up was needed. The phase's
granularity deviations are the standing ones,
stated plainly: the band
edge: the primitive walker from `TOP22(52629703877, 2)`
materialises the `SP(52629703874)` run as a
~52.6G-pair tuple list and OOM-kills in this cell;
the band-edge final was therefore verified at
classify granularity with the validated RLE
stepper — the walk TUP, `hGRIND_even` 26314851935,
TUP2_1, TDN, TUP, `CLEANG_even` 52629703873,
TRANS2_1, pop12 lands exactly on
`HB [52629703875; 31124249834; TOP22F] 105259407754 1 5 []`
— the same carry-over argument as the fence
(every classify step is a proved segment, so
occurrence carries over). The fence was verified
at classify granularity as in Phases 61–67; its
third test point is 157889111631 = 3 × 52629703877,
chosen outside
this phase's band (j22 ≤ 52629703877).

**Phase 69 (2026-11-29): the TOP22 state's twenty-third
descent mechanised as a fixed parse; TAIL2_END23
proved for 52629703878 ≤ j ≤ 157889111634 and reduced to
the TOP23-state core TAIL2_END24.** Phase 68 left
the core TAIL2_END23 — the TOP22 totality at
r22 = 2j, j ≥ 52629703878, where the GRIND23 pair
(r22 − 6, 2) at counter 52629703874 exceeds the
`CLEANG_even` floor r22 ≤ 105259407754 and the rounds
take the DIPDESC boundary a twenty-third time. Phase 69
traces that twenty-third descent in the new harness
`rocq/hsim69.py` (the RLE stepper first validated
by exact reproduction of the Phase 68 chains,
3566 steps at β = 2 and β = 3, of the Phase 67
chains, 3749 steps at each β, of the Phase 66
chains, 2547 steps at each β, of the Phase 65
chains, 25 steps at each β, of the Phase 64
chains, 3089 steps at each β, of the Phase 63
chains, 25 steps at each β, of the Phase 62
chains, 758 steps at each β, and of the
Phase 59/60/61 chains — 32370 steps in total,
0 mismatches; the classified chains at
(52629703878, 2) and (52629703878, 3) are 5261 steps each
to the era landing and identical modulo the β tail
over steps 1..5259 (the front plus all 5253 cascade
steps; the two closing steps are β-dependent by
design — TRANS2_1 then pop12 (β − 1)) — the parse is
(j, β)-uniform; the
TOP23 finals asserted verbatim at seven (j23, β)
points — all seven walked primitively; the
band edge j23 = 105259407757,
A = 210518815514 at classify granularity (see the fix-up
note); the twenty-fourth fence — the GRIND24 state
and the DIPGRIND (105259407754, r23 − 210518815514)
landing — asserted at j23 = 105259407758 /
105259407759 / 315778223271 at classify granularity;
a primitive-step audit. NO span-sliced walk queues
were built this phase (the Phase 56/57/58 queues'
remainders are still open; the assembled evidence
is in `build-logs-69/hsim69-parts-summary.txt`. The
mechanisation below does not depend on those
queues: every CASCADE69 step statement was fixed
by the chains at β = 2 and β = 3 before generation,
and the files are kernel-verified) and finds the
twenty-third descent is again a **fixed parse,
uniform in (j, β)** — a **long** one again
(5253 steps, against CASCADE68's 3558; cf.
CASCADE64's 3081):

- **TOP69_TO_TOP23**: TOP22's front (sTUP +
  `hGRIND_even` 26314851935 + TUP2_1 + TDN + sTUP —
  the Phase 68 front verbatim, reusing Grind36h's
  `S68h0` / `S68g1` / `S68g2`, Grind36a's
  `NUM68h` / `NUM68b` / `NUM68i'` and Grind36ab's
  `NUM68a`, plus the new `S69a1` and `S69f1`–`f3`)
  reaches GRIND23, and **DIPGRIND
  (52629703874, 2(j − 52629703877))** lands on the DIP23
  spine
  `HC [31124249834; 4658305774; 799795985; 506611408;
  65147335; 18363891; 10856905; 1852879; 1143805; 224399; 127988;
  12326; 1234; 407; 257; 35; 20; 0]
  0 3 2 ((1, 2)^52629703874 ++ W)`,
  W = ((2(j − 52629703877), 2) :: (1, 1) ::
  (1, 2)^(β − 1)).
- **CASCADE69** (a fixed parse of **5253 steps**;
  every frame and counter a literal; stated for an
  **arbitrary tail w**): dominated by sTUP (1189),
  TDN (757), pop12 (677), DIPGRIND (514),
  TUP2_1 (409), `hGRIND_even` (332), PUSH (296),
  PX2A (231) and POP (188), with TRANS2_1 (142),
  PUSHX (114), CLEANG_even (101), CLEANG_odd (86),
  PX2Bgen (67), PX2B0 (67), hGRIND (38)
  and PX2A0 (37), TRANS2_2 (7) and **DIPDESC (1)**
  making up the rest — the single DIPDESC step
  (cascade step 1332) is the first interior
  DIPDESC of the cascade series, discharged by
  the `DIPDESC` lemma of Grind7.v through a new
  branch in the generator;
  the frame **stands at 17 blocks** (after Phase 59's
  11 → 9 shrink, Phase 60's 9 → 9 standstill,
  Phase 61's 9 → 13 growth, Phase 62's 13 → 13
  standstill, Phase 63's 13 → 12 shrink,
  Phase 64's 12 → 13 growth, Phase 65's
  13 → 12 shrink, Phase 66's 12 → 16 growth,
  Phase 67's 16 → 13 shrink, Phase 68's 13 → 17
  growth and Phase 69's 17 → 17 standstill) — landing at the **TOP23 state**
  `HB [20232815075; 10247151613; 2999815991; 1774085758;
  269867176; 50857619; 31286212; 4825395; 735859; 399391;
  20959; 10624; 211; 111; 35; 20; 0]
  54204527085 1 105259407755 W`.
- **TOP23 closes by the size of r23 = 2(j −
  52629703877)**: r23 = 2 (**TOP69_2**: TRANS2_1 +
  CASCADE_POPFIN, A = 105259407755 + β); r23 = 4
  (**TOP69_4**: TUP + `hGRIND_even` 52629703875 +
  TRANS2_2 + CASCADE_POPFIN, A = β + 2); r23 = 6
  (**TOP69_6**: TUP + `hGRIND_even` 52629703875 +
  TUP2_1 + TDN + TRANS2_1 + CASCADE_POPFIN,
  A = β + 4); and band 23, 8 ≤ r23 ≤ 210518815514
  (**TOP69_BAND**, r23 = 2j23, 4 ≤ j23 ≤
  (105259407755 + 2): sTUP + `hGRIND_even` 52629703875 +
  TUP2_1 + TDN + sTUP
  onto GRIND24, then `CLEANG_even` at counter
  52629703874 — the floor (r23 − 8)/2 + 1 ≤ 52629703874
  is exactly r23 ≤ 210518815514 — then TRANS2_1 +
  CASCADE_POPFIN, A = r23 + β − 2).
- **The twenty-fourth fence**: at r23 ≥ 210518815516
  (j23 ≥ 105259407758; TOP22 parameter j ≥ 157889111635)
  the pair (r23 − 6, 2) at counter 105259407754 again
  exceeds the floor and the rounds take the
  DIPDESC boundary a twenty-fourth time; hsim69.py
  asserts the GRIND24 state and the twenty-fourth
  DIPGRIND landing there. The twenty-fourth descent
  is again expected to be a new cascade with
  different constants — the bands remain finite
  parses, not a cycle induction (the Phase 38
  strategic verdict, holding).

It is smaller than TAIL2_END23 on every axis: one
pair at one fixed TOP23 state (one full cycle below
the TOP22 state), and only the range j ≥ 157889111635 in
TOP22 parameters — the whole range
52629703878 ≤ j ≤ 157889111634 is proved. The core's range
shrank from [52629703878, ∞) to [157889111635, ∞); the band
width grew again (52629703877 → 105259407757).
Stated plainly: **TAIL2_END23 does NOT fall outright
in Phase 69 — it is PROVED for
52629703878 ≤ j ≤ 157889111634 and reduced, above that, to
TAIL2_END24**: via **`TAIL2_END23_of69`** and
**`ESC_ERA_LAW_69`**, and Loop.v Part 4ad's
**`ESC_ITER_BIG8_69` / `ESC_ITER_BIG8_69_step`**,
**H_LOOP's ESC side now rests on TAIL2_END24
alone**. The reduction chain CASCADE_LANDING →
CASCADE_STAGE4_BIG → CASCADE_STAGE4_TAIL →
TAIL2_BIG → TAIL2_END → TAIL2_END2 → TAIL2_END3 →
TAIL2_END4 → TAIL2_END5 → TAIL2_END6 → TAIL2_END7
→ TAIL2_END8 → TAIL2_END9 → TAIL2_END10 →
TAIL2_END11 → TAIL2_END12 → TAIL2_END13 →
TAIL2_END14 → TAIL2_END15 → TAIL2_END16 → TAIL2_END17
→ TAIL2_END18 → TAIL2_END19 → TAIL2_END20 → TAIL2_END21
→ TAIL2_END22 → TAIL2_END23 → TAIL2_END24
is fully mechanised. No F-24: every Phase 69
closing statement was machine-tested before
mechanisation, and the fence statements (and the
band edge) were machine-tested at classify
granularity (see the fix-up note).

**Mechanised (new files Grind37.v, Grind37a.v,
Grind37ab.v, Grind37c1–c15.v, Grind37e1–e185.v,
Grind37g1–g133.v, Grind37h.v, Grind37j.v, Grind37l.v,
Grind37m.v, Grind37m1–m30.v, Grind37n.v,
Grind37o.v, Grind37p.v, Grind37rep.v, Grind37s.v —
375 files; Loop.v 2702 lines).**
`CASCADE69` (as the composition of the 176
sub-lemmas `CASCADE69a`–`CASCADE69gt`),
`TOP69_TO_TOP23`, `TOP69_2`, `TOP69_4`, `TOP69_6`,
`TOP69_BAND`, the Definition `TAIL2_END24`,
`TAIL2_END23_of69`, `ESC_ERA_LAW_69`; Loop.v
Part 4ad adds `ESC_ITER_BIG8_69` /
`ESC_ITER_BIG8_69_step`.
Full clean rebuild of all **1355**
files passes (fresh copy `rebuild69/`; every file's
accepted build is untuned; all 1355 .vo
byte-identical to the working tree); the Phase 69 files' own 7
audits
and Loop.v's 61 audits report "Closed under the
global context" (378 closed audits across
all 1355 build logs, no Axioms sections); no
Admitted / Axiom / Parameter in the 217080 lines
of .v sources. The checkpointed phase10
background run was not disturbed (read-only
checks only; its checkpoint/log timestamps
remain 2026-11-24), and neither were the Phase 56
slice queues; the Phase 58 queues were stopped
by hand for the Phase 69 compiles and the clean
rebuild — and relaunched after the rebuild
completed (driver log `phase58-work/queues-driver.log`; the
queues' checkpoints persist on disk, the same
stop-for-compiles pattern Phases 58-68 used).

**Phase 69 fix-up note.** The Phase 68 lessons
were applied from the start — CASCADE69 split
into 176 sub-lemmas, the numeral identities
factored into `NUM69X*`, the repeat-list
identities as `REP69`, the factored S-forms and
closed side goals through pre-proved lemmas
(`S69f1`–`f3` / `S69a1` / `S69g1` / `S69g2` /
`S69h0`), the TOP23 front reusing Grind36h's
`S68h0` / `S68g1` / `S68g2`, Grind36a's
`NUM68h` / `NUM68b` / `NUM68i'` and Grind36ab's
`NUM68a` verbatim, every S-identity stated in
**atom form** from the start (the five
`NUM69b` / `NUM69e'` / `NUM69f'` / `NUM69i'` /
`NUM69j'` among them), and the **Horner route**
throughout for the `Grind37c*` div/mod
certificates, the `NUM69X` identities, the `S69r`
singletons, the `P69` premises and the segment
files' `closearith`; `TOP69_BAND`'s bound is
stated as `j ≤ (105259407755 + 2)`, not the folded
numeral, keeping kernel conversions syntactic.
The front's TUP2_1 step passes the predecessor
literal 52629703873 — exactly the pattern
`TOP68_TO_TOP22` used — and every conversion stays
syntactic. One generated-proof slip was caught
at the first compile and fixed in the generator
before the rebuild: at cascade step 1283 — the
cascade's only DIPGRIND step with r = 1 — the
DIPGRIND lemma form
`repeat (1, 2) A ++ ((1, 2) :: w)` and the chain
cfg form `repeat (1, 2) (A + 1) ++ w` of the
target stack are not syntactically equal, and
conversion between them normalises the tail,
which — with tail repeats ≥ 10^10 in the
segments from CASCADE69am onward — stack-overflowed
coqc (isolated reproduction: `reflexivity` on
the bare stack equality at the giant tail
OOM-kills in this cell; the same equality at a
small tail passes). `gen69.py` now bridges
exactly that step: DIPGRIND onto its native
form, then a rewrite by an inline snoc identity
for pair lists, a `change` (one head unfold)
and `hsteps_refl` — every step syntactic, no
conversion over the tail. No other step type
has the merge gap (the one interior DIPDESC
step, cascade step 1332, already has the cfg
form). The phase's
granularity deviations are the standing ones,
stated plainly: the band
edge: the primitive walker from `TOP23(105259407757, 2)`
materialises the `SP(105259407754)` run as a
~105G-pair tuple list and OOM-kills in this cell;
the band-edge final was therefore verified at
classify granularity with the validated RLE
stepper — the walk sTUP, `hGRIND_even` 52629703875,
TUP2_1, TDN, sTUP, `CLEANG_even` 105259407753,
TRANS2_1, pop12 lands exactly on
`HB [105259407755; 54204527085; TOP23F] 210518815514 1 5 []`
— the same carry-over argument as the fence
(every classify step is a proved segment, so
occurrence carries over). The fence was verified
at classify granularity as in Phases 61–68; its
third test point is 315778223271 = 3 × 105259407757,
chosen outside
this phase's band (j23 ≤ 105259407757).

**Phase 70 (2026-11-30): the TOP23 state's twenty-fourth
descent mechanised as a fixed parse; TAIL2_END24
proved for 105259407758 ≤ j ≤ 329517120206 and reduced to
the TOP24-state core TAIL2_END25.** Phase 69 left
the core TAIL2_END24 — the TOP23 totality at
r23 = 2j, j ≥ 105259407758, where the GRIND24 pair
(r23 − 6, 2) at counter 105259407754 exceeds the
`CLEANG_even` floor r23 ≤ 210518815514 and the rounds
take the DIPDESC boundary a twenty-fourth time. Phase 70
traces that twenty-fourth descent in the new harness
`rocq/hsim70.py` (the RLE stepper first validated
by exact reproduction of the Phase 59–69 chains
— 42892 steps in total across the eleven phases,
0 mismatches; the classified chains at
(105259407758, 2) and (105259407758, 3) are 3244 steps each
to the era landing and identical modulo the β tail
over steps 1..3242 (the front plus all 3236 cascade
steps; the two closing steps are β-dependent by
design — TRANS2_1 then pop12 (β − 1)) — the parse is
(j, β)-uniform; the
TOP24 finals asserted verbatim at seven (j24, β)
points — all seven walked primitively; the
band edge j24 = 224257712449,
A = 448515424898 at classify granularity (see the fix-up
note); the twenty-fifth fence — the GRIND25 state
and the DIPGRIND (224257712446, r24 − 448515424898)
landing — asserted at j24 = 224257712450 /
224257712451 / 672773137347 at classify granularity;
a primitive-step audit. NO span-sliced walk queues
were built this phase (the Phase 56/57/58 queues'
remainders are still open; the assembled evidence
is in `build-logs-70/hsim70-parts-summary.txt`. The
mechanisation below does not depend on those
queues: every CASCADE70 step statement was fixed
by the chains at β = 2 and β = 3 before generation,
and the files are kernel-verified) and finds the
twenty-fourth descent is again a **fixed parse,
uniform in (j, β)** — a **shorter** one this time
(3236 steps, against CASCADE69's 5253; cf.
CASCADE64's 3081):

- **TOP70_TO_TOP24**: TOP23's front (sTUP +
  `hGRIND_even` 52629703875 + TUP2_1 + TDN + sTUP —
  the Phase 69 front verbatim, reusing Grind37h's
  `S69h0` / `S69g1` / `S69g2`, Grind37a's
  `NUM69h` / `NUM69b` / `NUM69i'` and Grind37ab's
  `NUM69a`, plus the new `S70a1` and `S70f1`–`f3`)
  reaches GRIND24, and **DIPGRIND
  (105259407754, 2(j − 105259407757))** lands on the DIP24
  spine
  `HC [54204527085; 20232815075; 10247151613; 2999815991;
  1774085758; 269867176; 50857619; 31286212; 4825395; 735859; 399391;
  20959; 10624; 211; 111; 35; 20; 0]
  0 3 2 ((1, 2)^105259407754 ++ W)`,
  W = ((2(j − 105259407757), 2) :: (1, 1) ::
  (1, 2)^(β − 1)).
- **CASCADE70** (a fixed parse of **3236 steps**;
  every frame and counter a literal; stated for an
  **arbitrary tail w**): dominated by sTUP (726),
  TDN (472), pop12 (423), DIPGRIND (320),
  TUP2_1 (256), `hGRIND_even` (204), PUSH (183),
  PX2A (140) and POP (116), with TRANS2_1 (86),
  PUSHX (77), CLEANG_even (61), CLEANG_odd (50),
  PX2B0 (39), PX2Bgen (38), PX2A0 (27), hGRIND (15)
  and TRANS2_2 (3) making up the rest — notably
  **no interior DIPDESC step and no DIPGRIND step
  with r = 1**, so both of the generator's Phase 69
  special branches (the interior-DIPDESC emission
  and the r = 1 merge-gap bridge) go unused this
  phase; the last cascade step is a pop12 singleton
  at counter 105259407756, discharged by the
  factored `S70r` route;
  the frame **grows to 21 blocks** (after Phase 59's
  11 → 9 shrink, Phase 60's 9 → 9 standstill,
  Phase 61's 9 → 13 growth, Phase 62's 13 → 13
  standstill, Phase 63's 13 → 12 shrink,
  Phase 64's 12 → 13 growth, Phase 65's
  13 → 12 shrink, Phase 66's 12 → 16 growth,
  Phase 67's 16 → 13 shrink, Phase 68's 13 → 17
  growth, Phase 69's 17 → 17 standstill and
  Phase 70's 17 → 21 growth) — landing at the **TOP24 state**
  `HB [26232447061; 3052983444; 1181183951; 735811771;
  83962875; 42618613; 20005395; 11093051; 2675963; 1361450;
  131450; 43587; 24413; 5311; 2881; 1065; 556; 50; 14; 5]
  149972557538 1 224257712447 W`.
- **TOP24 closes by the size of r24 = 2(j −
  105259407757)**: r24 = 2 (**TOP70_2**: TRANS2_1 +
  CASCADE_POPFIN, A = 224257712447 + β); r24 = 4
  (**TOP70_4**: TUP + `hGRIND_even` 112128856221 +
  TRANS2_2 + CASCADE_POPFIN, A = β + 2); r24 = 6
  (**TOP70_6**: TUP + `hGRIND_even` 112128856221 +
  TUP2_1 + TDN + TRANS2_1 + CASCADE_POPFIN,
  A = β + 4); and band 24, 8 ≤ r24 ≤ 448515424898
  (**TOP70_BAND**, r24 = 2j24, 4 ≤ j24 ≤
  (224257712447 + 2): sTUP + `hGRIND_even` 112128856221 +
  TUP2_1 + TDN + sTUP
  onto GRIND25, then `CLEANG_even` at counter
  105259407754 — the floor (r24 − 8)/2 + 1 ≤ 105259407754
  is exactly r24 ≤ 448515424898 — then TRANS2_1 +
  CASCADE_POPFIN, A = r24 + β − 2).
- **The twenty-fifth fence**: at r24 ≥ 448515424900
  (j24 ≥ 224257712450; TOP23 parameter j ≥ 329517120207)
  the pair (r24 − 6, 2) at counter 224257712446 again
  exceeds the floor and the rounds take the
  DIPDESC boundary a twenty-fifth time; hsim70.py
  asserts the GRIND25 state and the twenty-fifth
  DIPGRIND landing there. The twenty-fifth descent
  is again expected to be a new cascade with
  different constants — the bands remain finite
  parses, not a cycle induction (the Phase 38
  strategic verdict, holding).

It is smaller than TAIL2_END24 on every axis: one
pair at one fixed TOP24 state (one full cycle below
the TOP23 state), and only the range j ≥ 329517120207 in
TOP23 parameters — the whole range
105259407758 ≤ j ≤ 329517120206 is proved. The core's range
shrank from [105259407758, ∞) to [329517120207, ∞); the band
width grew again (105259407757 → 224257712449).
Stated plainly: **TAIL2_END24 does NOT fall outright
in Phase 70 — it is PROVED for
105259407758 ≤ j ≤ 329517120206 and reduced, above that, to
TAIL2_END25**: via **`TAIL2_END24_of70`** and
**`ESC_ERA_LAW_70`**, and Loop.v Part 4ae's
**`ESC_ITER_BIG8_70` / `ESC_ITER_BIG8_70_step`**,
**H_LOOP's ESC side now rests on TAIL2_END25
alone**. The reduction chain CASCADE_LANDING →
CASCADE_STAGE4_BIG → CASCADE_STAGE4_TAIL →
TAIL2_BIG → TAIL2_END → TAIL2_END2 → TAIL2_END3 →
TAIL2_END4 → TAIL2_END5 → TAIL2_END6 → TAIL2_END7
→ TAIL2_END8 → TAIL2_END9 → TAIL2_END10 →
TAIL2_END11 → TAIL2_END12 → TAIL2_END13 →
TAIL2_END14 → TAIL2_END15 → TAIL2_END16 → TAIL2_END17
→ TAIL2_END18 → TAIL2_END19 → TAIL2_END20 → TAIL2_END21
→ TAIL2_END22 → TAIL2_END23 → TAIL2_END24 → TAIL2_END25
is fully mechanised. No F-25: every Phase 70
closing statement was machine-tested before
mechanisation, and the fence statements (and the
band edge) were machine-tested at classify
granularity (see the fix-up note).

**Mechanised (new files Grind38.v, Grind38a.v,
Grind38ab.v, Grind38c1–c15.v, Grind38e1–e92.v,
Grind38g1–g71.v, Grind38h.v, Grind38j.v, Grind38l.v,
Grind38m.v, Grind38m1–m14.v, Grind38n.v,
Grind38o.v, Grind38p.v, Grind38rep.v, Grind38s.v —
204 files; Loop.v 2765 lines).**
`CASCADE70` (as the composition of the 115
sub-lemmas `CASCADE70a`–`CASCADE70dk`),
`TOP70_TO_TOP24`, `TOP70_2`, `TOP70_4`, `TOP70_6`,
`TOP70_BAND`, the Definition `TAIL2_END25`,
`TAIL2_END24_of70`, `ESC_ERA_LAW_70`; Loop.v
Part 4ae adds `ESC_ITER_BIG8_70` /
`ESC_ITER_BIG8_70_step`.
Full clean rebuild of all **1559**
files passes (fresh copy `rebuild70/`; every file's
accepted build is untuned; all 1559 .vo
byte-identical to the working tree); the Phase 70 files' own 7
audits
and Loop.v's 61 audits report "Closed under the
global context" (385 closed audits across
all 1559 build logs, no Axioms sections); no
Admitted / Axiom / Parameter in the 243238 lines
of .v sources. The checkpointed phase10
background run was not disturbed (read-only
checks only; its checkpoint/log timestamps
remain 2026-11-24), and neither were the Phase 56
slice queues; the Phase 58 queues were stopped
by hand for the Phase 70 compiles and the clean
rebuild — and relaunched after the rebuild
completed (driver log `phase58-work/queues-driver.log`; the
queues' checkpoints persist on disk, the same
stop-for-compiles pattern Phases 58-69 used).

**Phase 70 fix-up note.** The Phase 68/69 lessons
were applied from the start — CASCADE70 split
into 115 sub-lemmas, the numeral identities
factored into `NUM70X*`, the repeat-list
identities as `REP70`, the factored S-forms and
closed side goals through pre-proved lemmas
(`S70f1`–`f3` / `S70a1` / `S70g1` / `S70g2` /
`S70h0`), the TOP24 front reusing Grind37h's
`S69h0` / `S69g1` / `S69g2`, Grind37a's
`NUM69h` / `NUM69b` / `NUM69i'` and Grind37ab's
`NUM69a` verbatim, every S-identity stated in
**atom form** from the start (the five
`NUM70b` / `NUM70e'` / `NUM70f'` / `NUM70i'` /
`NUM70j'` among them), and the **Horner route**
throughout for the `Grind38c*` div/mod
certificates, the `NUM70X` identities, the `S70r`
singletons, the `P70` premises and the segment
files' `closearith`; `TOP70_BAND`'s bound is
stated as `j ≤ (224257712447 + 2)`, not the folded
numeral, keeping kernel conversions syntactic.
The front's TUP2_1 step passes the predecessor
literal 105259407753 — exactly the pattern
`TOP69_TO_TOP23` used — and every conversion stays
syntactic. The cascade itself had no
generated-proof slip: CASCADE70 contains no
DIPGRIND step with r = 1 and no interior DIPDESC
step, so the two Phase 69 generator branches for
those cases were carried over but never
exercised; the cascade's only unusual step is
its last, a pop12 singleton at counter
105259407756, discharged by the factored `S70r`
route like the other big singletons. One slip
did occur in the tail generator and was caught
at compile time: `write_tail70b.py`'s
`hGRIND_even` argument was the single token
`@T69@` in all three tail files, with `T69`
defined as 105259407755 — the tail adapter's
blanket literal pair ('52629703875',
'105259407755') had clobbered the correct
definition `T69 = 52629703875`, and the TOP24
closings' templates used `@T69@` where `@T70@`
belonged. With the wrong parameter, `apply`'s
unification against the 2t + 4 counter goal fell
into conversion on the huge atoms and
`Grind38n` was OOM-killed twice; the correct
values are pinned independently by the premise
lemmas (`S69g1` / `S69g2` for the TOP23 front,
t = 52629703875; `S70g1` / `S70g2` and `NUM70a`
for the TOP24 closings, t = 112128856221 —
`Grind38p` already had it right). The fix was
made in the generator, never in the generated
files, and the regenerated `Grind38l` /
`Grind38n` / `Grind38o` differ from the first
generation in exactly that one literal each
(`Grind38m` byte-identical); the files then
compiled in seconds, as in every previous
phase. Two adapter slips were caught and
fixed in the Phase 70 generator adapters before
any file was generated (a stale comment pair in
the tail-c adapter, and an unfilled `@T68@` token
in the front lemma's `hGRIND_even` line, renamed
to `@T69@` after the token-table pairs). The phase's
granularity deviations are the standing ones,
stated plainly: the band
edge: the primitive walker from `TOP24(224257712449, 2)`
materialises the `SP(224257712446)` run as a
~224G-pair tuple list and OOM-kills in this cell;
the band-edge final was therefore verified at
classify granularity with the validated RLE
stepper — the walk sTUP, `hGRIND_even` 112128856221,
TUP2_1, TDN, sTUP, `CLEANG_even` 224257712445,
TRANS2_1, pop12 lands exactly on
`HB [224257712447; 149972557538; TOP24F] 448515424898 1 5 []`
— the same carry-over argument as the fence
(every classify step is a proved segment, so
occurrence carries over). The fence was verified
at classify granularity as in Phases 61–69; its
third test point is 672773137347 = 3 × 224257712449,
chosen outside
this phase's band (j24 ≤ 224257712449).

**Phase 71 (2026-11-30): the TOP24 state's twenty-fifth
descent mechanised as a fixed parse; TAIL2_END25
proved for 224257712450 ≤ j ≤ 672773137350 and reduced to
the TOP25-state core TAIL2_END26.** Phase 70 left
the core TAIL2_END25 — the TOP24 totality at
r24 = 2j, j ≥ 224257712450, where the GRIND25 pair
(r24 − 6, 2) at counter 224257712446 exceeds the
`CLEANG_even` floor r24 ≤ 448515424898 and the rounds
take the DIPDESC boundary a twenty-fifth time. Phase 71
traces that twenty-fifth descent in the new harness
`rocq/hsim71.py` (the RLE stepper first validated
by exact reproduction of the Phase 59–70 chains
— 49380 steps in total across the twelve phases,
0 mismatches; the classified chains at
(224257712450, 2) and (224257712450, 3) are 781 steps each
to the era landing and identical modulo the β tail
over steps 1..779 (the front plus all 773 cascade
steps; the two closing steps are β-dependent by
design — TRANS2_1 then pop12 (β − 1)) — the parse is
(j, β)-uniform; the
TOP25 finals asserted verbatim at seven (j25, β)
points — all seven walked primitively; the
band edge j25 = 448515424901,
A = 897030849802 at classify granularity (see the fix-up
note); the twenty-sixth fence — the GRIND26 state
and the DIPGRIND (448515424898, r25 − 897030849802)
landing — asserted at j25 = 448515424902 /
448515424903 / 1345546274703 at classify granularity;
a primitive-step audit. NO span-sliced walk queues
were built this phase (the Phase 56/57/58 queues'
remainders are still open; the assembled evidence
is in `build-logs-71/hsim71-parts-summary.txt`. The
mechanisation below does not depend on those
queues: every CASCADE71 step statement was fixed
by the chains at β = 2 and β = 3 before generation,
and the files are kernel-verified) and finds the
twenty-fifth descent is again a **fixed parse,
uniform in (j, β)** — a **much shorter** one this time
(773 steps, against CASCADE70's 3236; cf.
CASCADE64's 3081):

- **TOP71_TO_TOP25**: TOP24's front (sTUP +
  `hGRIND_even` 112128856221 + TUP2_1 + TDN + sTUP —
  the Phase 70 front verbatim, reusing Grind38h's
  `S70h0` / `S70g1` / `S70g2`, Grind38a's
  `NUM70h` / `NUM70b` / `NUM70i'` and Grind38ab's
  `NUM70a`, plus the new `S71a1` and `S71f1`–`f3`)
  reaches GRIND25, and **DIPGRIND
  (224257712446, 2(j − 224257712449))** lands on the DIP25
  spine
  `HC [149972557538; 26232447061; 3052983444; 1181183951;
  735811771; 83962875; 42618613; 20005395; 11093051; 2675963; 1361450;
  131450; 43587; 24413; 5311; 2881; 1065; 556; 50; 14; 5]
  0 3 2 ((1, 2)^224257712446 ++ W)`,
  W = ((2(j − 224257712449), 2) :: (1, 1) ::
  (1, 2)^(β − 1)).
- **CASCADE71** (a fixed parse of **773 steps**;
  every frame and counter a literal; stated for an
  **arbitrary tail w**): dominated by sTUP (173),
  TDN (111), pop12 (102), DIPGRIND (74),
  TUP2_1 (60), `hGRIND_even` (49), PUSH (44),
  PX2A (36) and POP (31), with TRANS2_1 (18),
  CLEANG_odd (17), PUSHX (16), CLEANG_even (14),
  PX2Bgen (9), PX2B0 (9), PX2A0 (5), hGRIND (4)
  and TRANS2_2 (1) making up the rest — again
  **no interior DIPDESC step and no DIPGRIND step
  with r = 1**, so both of the generator's Phase 69
  special branches (the interior-DIPDESC emission
  and the r = 1 merge-gap bridge) go unused this
  phase; the last cascade step is a pop12 singleton
  at counter 224257712448, discharged by the
  factored `S71r` route;
  the frame **shrinks to 16 blocks** (after Phase 59's
  11 → 9 shrink, Phase 60's 9 → 9 standstill,
  Phase 61's 9 → 13 growth, Phase 62's 13 → 13
  standstill, Phase 63's 13 → 12 shrink,
  Phase 64's 12 → 13 growth, Phase 65's
  13 → 12 shrink, Phase 66's 12 → 16 growth,
  Phase 67's 16 → 13 shrink, Phase 68's 13 → 17
  growth, Phase 69's 17 → 17 standstill,
  Phase 70's 17 → 21 growth and Phase 71's
  21 → 16 shrink) — landing at the **TOP25 state**
  `HB [52464894125; 26923062600; 2589186773; 1601251241;
  221248228; 27158224; 1360629; 831320; 150379; 91276;
  10676; 1391; 225; 48; 5]
  321765375861 1 448515424899 W`.
- **TOP25 closes by the size of r25 = 2(j −
  224257712449)**: r25 = 2 (**TOP71_2**: TRANS2_1 +
  CASCADE_POPFIN, A = 448515424899 + β); r25 = 4
  (**TOP71_4**: TUP + `hGRIND_even` 224257712447 +
  TRANS2_2 + CASCADE_POPFIN, A = β + 2); r25 = 6
  (**TOP71_6**: TUP + `hGRIND_even` 224257712447 +
  TUP2_1 + TDN + TRANS2_1 + CASCADE_POPFIN,
  A = β + 4); and band 25, 8 ≤ r25 ≤ 897030849802
  (**TOP71_BAND**, r25 = 2j25, 4 ≤ j25 ≤
  (448515424899 + 2): sTUP + `hGRIND_even` 224257712447 +
  TUP2_1 + TDN + sTUP
  onto GRIND26, then `CLEANG_even` at counter
  224257712446 — the floor (r25 − 8)/2 + 1 ≤ 224257712446
  is exactly r25 ≤ 897030849802 — then TRANS2_1 +
  CASCADE_POPFIN, A = r25 + β − 2).
- **The twenty-sixth fence**: at r25 ≥ 897030849804
  (j25 ≥ 448515424902; TOP24 parameter j ≥ 672773137351)
  the pair (r25 − 6, 2) at counter 448515424898 again
  exceeds the floor and the rounds take the
  DIPDESC boundary a twenty-sixth time; hsim71.py
  asserts the GRIND26 state and the twenty-sixth
  DIPGRIND landing there. The twenty-sixth descent
  is again expected to be a new cascade with
  different constants — the bands remain finite
  parses, not a cycle induction (the Phase 38
  strategic verdict, holding).

It is smaller than TAIL2_END25 on every axis: one
pair at one fixed TOP25 state (one full cycle below
the TOP24 state), and only the range j ≥ 672773137351 in
TOP24 parameters — the whole range
224257712450 ≤ j ≤ 672773137350 is proved. The core's range
shrank from [224257712450, ∞) to [672773137351, ∞); the band
width grew again (224257712449 → 448515424901).
Stated plainly: **TAIL2_END25 does NOT fall outright
in Phase 71 — it is PROVED for
224257712450 ≤ j ≤ 672773137350 and reduced, above that, to
TAIL2_END26**: via **`TAIL2_END25_of71`** and
**`ESC_ERA_LAW_71`**, and Loop.v Part 4af's
**`ESC_ITER_BIG8_71` / `ESC_ITER_BIG8_71_step`**,
**H_LOOP's ESC side now rests on TAIL2_END26
alone**. The reduction chain CASCADE_LANDING →
CASCADE_STAGE4_BIG → CASCADE_STAGE4_TAIL →
TAIL2_BIG → TAIL2_END → TAIL2_END2 → TAIL2_END3 →
TAIL2_END4 → TAIL2_END5 → TAIL2_END6 → TAIL2_END7
→ TAIL2_END8 → TAIL2_END9 → TAIL2_END10 →
TAIL2_END11 → TAIL2_END12 → TAIL2_END13 →
TAIL2_END14 → TAIL2_END15 → TAIL2_END16 → TAIL2_END17
→ TAIL2_END18 → TAIL2_END19 → TAIL2_END20 → TAIL2_END21
→ TAIL2_END22 → TAIL2_END23 → TAIL2_END24 → TAIL2_END25
→ TAIL2_END26
is fully mechanised. No F-26: every Phase 71
closing statement was machine-tested before
mechanisation, and the fence statements (and the
band edge) were machine-tested at classify
granularity (see the fix-up note).

**Mechanised (new files Grind39.v, Grind39a.v,
Grind39ab.v, Grind39c1–c15.v, Grind39e1–e79.v,
Grind39g1–g30.v, Grind39h.v, Grind39j.v, Grind39l.v,
Grind39m.v, Grind39m1–m13.v, Grind39n.v,
Grind39o.v, Grind39p.v, Grind39rep.v, Grind39s.v —
149 files; Loop.v 2828 lines).**
`CASCADE71` (as the composition of the 41
sub-lemmas `CASCADE71a`–`CASCADE71ao`),
`TOP71_TO_TOP25`, `TOP71_2`, `TOP71_4`, `TOP71_6`,
`TOP71_BAND`, the Definition `TAIL2_END26`,
`TAIL2_END25_of71`, `ESC_ERA_LAW_71`; Loop.v
Part 4af adds `ESC_ITER_BIG8_71` /
`ESC_ITER_BIG8_71_step`.
Full clean rebuild of all **1708**
files passes (fresh copy `rebuild71/`; every file's
accepted build is untuned; all 1708 .vo
byte-identical to the working tree); the Phase 71 files' own 7
audits
and Loop.v's 61 audits report "Closed under the
global context" (392 closed audits across
all 1708 build logs, no Axioms sections); no
Admitted / Axiom / Parameter in the 252375 lines
of .v sources. The checkpointed phase10
background run was not disturbed (read-only
checks only; its checkpoint/log timestamps
remain 2026-11-24), and neither were the Phase 56
slice queues; the Phase 58 queues were stopped
by hand for the Phase 71 compiles and the clean
rebuild — and relaunched after the rebuild
completed (driver log `phase58-work/queues-driver.log`; the
queues' checkpoints persist on disk, the same
stop-for-compiles pattern Phases 58-70 used).

**Phase 71 fix-up note.** The Phase 68/69/70 lessons
were applied from the start — CASCADE71 split
into 41 sub-lemmas, the numeral identities
factored into `NUM71X*`, the repeat-list
identities as `REP71`, the factored S-forms and
closed side goals through pre-proved lemmas
(`S71f1`–`f3` / `S71a1` / `S71g1` / `S71g2` /
`S71h0`), the TOP25 front reusing Grind38h's
`S70h0` / `S70g1` / `S70g2`, Grind38a's
`NUM70h` / `NUM70b` / `NUM70i'` and Grind38ab's
`NUM70a` verbatim, every S-identity stated in
**atom form** from the start (the five
`NUM71b` / `NUM71e'` / `NUM71f'` / `NUM71i'` /
`NUM71j'` among them), and the **Horner route**
throughout for the `Grind39c*` div/mod
certificates, the `NUM71X` identities, the `S71r`
singletons, the `P71` premises and the segment
files' `closearith`; `TOP71_BAND`'s bound is
stated as `j ≤ (448515424899 + 2)`, not the folded
numeral, keeping kernel conversions syntactic.
The front's TUP2_1 step passes the predecessor
literal 224257712445 — exactly the pattern
`TOP70_TO_TOP24` used — and every conversion stays
syntactic. The Phase 70 tail-generator lesson was
applied structurally: the tail files use DISTINCT
`hGRIND_even` parameter tokens (`@T70@` for the
TOP24 front, value 112128856221; `@T71@` for the
TOP25 closings, value 224257712447), the front
definition is written by a dedicated adapter
pair, and before compiling, every `hGRIND_even`
literal in the generated files was pinned against
the premise lemmas (`S70g1` / `S70g2` in
Grind38h.v for the front; `S71g1` / `S71g2` in
Grind39h.v for the closings) and a stale-literal
sweep over all Grind39 files came back empty —
no Grind39 tail file was OOM-killed. The cascade
itself had no generated-proof slip: CASCADE71
contains no DIPGRIND step with r = 1 and no
interior DIPDESC step, so the two Phase 69
generator branches for those cases were carried
over but never exercised; the cascade's only
unusual step is its last, a pop12 singleton at
counter 224257712448, discharged by the factored
`S71r` route like the other big singletons. One
slip did occur in the tail companion and was
caught at compile time: Phase 71 is a CARRY phase
for the `NUM71a` summand decomposition
(ms = 224257712447 mod 2^20 = 860479, and
2·ms + 4 = 2^20 + 672386), where the generator's
carry branch leaves the ring lemma `R71a2` to
reshape the goal — the bare `rewrite R71a2.`
stack-overflows at this scale, the fully-applied
`exact (R71a2 …)` route stack-overflows in
conversion, and the eqb / vm_compute route on
the full identity OOM-kills (all three
machine-tested; Phase 70 was a non-carry phase —
2·ms + 4 = mx exactly — so its `E70a2` route
never exercised this branch). The fix was made
in the generator: the carry branch now emits
the SMALL quotient identity `E71a2`
(213868 + 213868 + 1 = 427737, by eqb / vm_compute
on small numbers) and rewrites with the FULLY
INSTANTIATED `R71a2`, then `E71a2`, so the
closing reflexivity is syntactic; `Grind39ab`
then compiled in seconds. Two further adapter
slips were caught and fixed before (or at)
generation: the first `write_tail71c.py` run
wrote its output over `rocq/Grind38p.v` (the
tail-c adapter lacked the output-filename pair);
`Grind38p.v` was restored byte-identical from
`rebuild70/` (md5 6767c65484365c4b05272cf4c294218b,
matching the submission copy), the pair was
fixed at the specific-line level, and the
re-run wrote `Grind39p.v` correctly; and
`write_tail71b.py`'s first run failed on an
un-renamed `S24` in its frame literal (the
blanket S/SH pairs were missing from the
tail-b adapter) — added and re-ran. The phase's
granularity deviations are the standing ones,
stated plainly: the band
edge: the primitive walker from `TOP25(448515424901, 2)`
materialises the `SP(224257712446)` run as a
~448G-pair tuple list and OOM-kills in this cell;
the band-edge final was therefore verified at
classify granularity with the validated RLE
stepper — the walk sTUP, `hGRIND_even` 224257712447,
TUP2_1, TDN, sTUP, `CLEANG_even` 448515424897,
TRANS2_1, pop12 lands exactly on
`HB [448515424899; 321765375861; TOP25F] 897030849802 1 5 []`
— the same carry-over argument as the fence
(every classify step is a proved segment, so
occurrence carries over). The fence was verified
at classify granularity as in Phases 61–70; its
third test point is 1345546274703 = 3 × 448515424901,
chosen outside
this phase's band (j25 ≤ 448515424901).

**Phase 72 (2026-12-01): the TOP25 state's twenty-sixth
descent mechanised as a fixed parse; TAIL2_END26
proved for 448515424902 ≤ j ≤ 1352522285804 and reduced to
the TOP26-state core TAIL2_END27.** Phase 71 left
the core TAIL2_END26 — the TOP25 totality at
r25 = 2j, j ≥ 448515424902, where the GRIND26 pair
(r25 − 6, 2) at counter 448515424898 exceeds the
`CLEANG_even` floor r25 ≤ 897030849802 and the rounds
take the DIPDESC boundary a twenty-sixth time. Phase 72
traces that twenty-sixth descent in the new harness
`rocq/hsim72.py` (the RLE stepper first validated
by exact reproduction of the Phase 59–71 chains
— 50942 steps in total across the thirteen phases,
0 mismatches; the classified chains at
(448515424902, 2) and (448515424902, 3) are 9941 steps each
to the era landing and identical modulo the β tail
over steps 1..9939 (the front plus all 9933 cascade
steps; the two closing steps are β-dependent by
design — TRANS2_1 then pop12 (β − 1)) — the parse is
(j, β)-uniform; the
TOP26 finals asserted verbatim at seven (j26, β)
points — all seven walked primitively; the
band edge j26 = 904006860901,
A = 1808013721806 at classify granularity (see the fix-up
note); the twenty-seventh fence — the GRIND27 state
and the DIPGRIND (904006860900, r26 − 1808013721806)
landing — asserted at j26 = 904006860904 /
904006860905 / 2712020582709 at classify granularity;
a primitive-step audit. NO span-sliced walk queues
were built this phase (the Phase 56/57/58 queues'
remainders are still open; the assembled evidence
is in `build-logs-72/hsim72-parts-summary.txt`. The
mechanisation below does not depend on those
queues: every CASCADE72 step statement was fixed
by the chains at β = 2 and β = 3 before generation,
and the files are kernel-verified) and finds the
twenty-sixth descent is again a **fixed parse,
uniform in (j, β)** — a **much longer** one this time
(9933 steps, against CASCADE71's 773; the longest
fixed parse of the series, cf. CASCADE70's 3236):

- **TOP72_TO_TOP26**: TOP25's front (sTUP +
  `hGRIND_even` 224257712447 + TUP2_1 + TDN + sTUP —
  the Phase 71 front verbatim, reusing Grind39h's
  `S71h0` / `S71g1` / `S71g2`, Grind39a's
  `NUM71h` / `NUM71b` / `NUM71i'` and Grind39ab's
  `NUM71a`, plus the new `S72a1` and `S72f1`–`f3`)
  reaches GRIND26, and **DIPGRIND
  (448515424898, 2(j − 448515424901))** lands on the DIP26
  spine
  `HC [321765375861; 52464894125; 26923062600; 2589186773;
  1601251241; 221248228; 27158224; 1360629; 831320; 150379; 91276;
  10676; 1391; 225; 48; 5]
  0 3 2 ((1, 2)^448515424898 ++ W)`,
  W = ((2(j − 448515424901), 2) :: (1, 1) ::
  (1, 2)^(β − 1)).
- **CASCADE72** (a fixed parse of **9933 steps**;
  every frame and counter a literal; stated for an
  **arbitrary tail w**): dominated by sTUP (2230),
  TDN (1440), pop12 (1298), DIPGRIND (982),
  TUP2_1 (785), `hGRIND_even` (632), PUSH (555),
  PX2A (433) and POP (361), with TRANS2_1 (262),
  PUSHX (229), CLEANG_even (182), CLEANG_odd (163),
  PX2Bgen (121), PX2B0 (121), PX2A0 (79), hGRIND (49)
  and TRANS2_2 (11) making up the rest — again
  **no interior DIPDESC step and no DIPGRIND step
  with r = 1**, so both of the generator's Phase 69
  special branches (the interior-DIPDESC emission
  and the r = 1 merge-gap bridge) go unused this
  phase; the last cascade step is a pop12 singleton
  at counter 448515424900, discharged by the
  factored `S72r` route;
  the frame **grows to 20 blocks** (after Phase 59's
  11 → 9 shrink, Phase 60's 9 → 9 standstill,
  Phase 61's 9 → 13 growth, Phase 62's 13 → 13
  standstill, Phase 63's 13 → 12 shrink,
  Phase 64's 12 → 13 growth, Phase 65's
  13 → 12 shrink, Phase 66's 12 → 16 growth,
  Phase 67's 16 → 13 shrink, Phase 68's 13 → 17
  growth, Phase 69's 17 → 17 standstill,
  Phase 70's 17 → 21 growth, Phase 71's 21 → 16
  shrink and Phase 72's 16 → 20 growth) — landing at the **TOP26 state**
  `HB [145941053091; 22294047517; 11347936802; 5868482479;
  3006963066; 245140838; 31687688; 13880557; 8471662;
  1060669; 174239; 104511; 17481; 12514; 2964; 523; 265; 14; 5]
  658375001412 1 904006860901 W`.
- **TOP26 closes by the size of r26 = 2(j −
  448515424901)**: r26 = 2 (**TOP72_2**: TRANS2_1 +
  CASCADE_POPFIN, A = 904006860901 + β); r26 = 4
  (**TOP72_4**: TUP + `hGRIND_even` 452003430448 +
  TRANS2_2 + CASCADE_POPFIN, A = β + 2); r26 = 6
  (**TOP72_6**: TUP + `hGRIND_even` 452003430448 +
  TUP2_1 + TDN + TRANS2_1 + CASCADE_POPFIN,
  A = β + 4); and band 26, 8 ≤ r26 ≤ 1808013721806
  (**TOP72_BAND**, r26 = 2j26, 4 ≤ j26 ≤
  (904006860901 + 2): sTUP + `hGRIND_even` 452003430448 +
  TUP2_1 + TDN + sTUP
  onto GRIND27, then `CLEANG_even` at counter
  904006860900 — the floor (r26 − 8)/2 + 1 ≤ 904006860900
  is exactly r26 ≤ 1808013721806 — then TRANS2_1 +
  CASCADE_POPFIN, A = r26 + β − 2).
- **The twenty-seventh fence**: at r26 ≥ 1808013721808
  (j26 ≥ 904006860904; TOP25 parameter j ≥ 1352522285805)
  the pair (r26 − 6, 2) at counter 904006860900 again
  exceeds the floor and the rounds take the
  DIPDESC boundary a twenty-seventh time; hsim72.py
  asserts the GRIND27 state and the twenty-seventh
  DIPGRIND landing there. The twenty-seventh descent
  is again expected to be a new cascade with
  different constants — the bands remain finite
  parses, not a cycle induction (the Phase 38
  strategic verdict, holding).

It is smaller than TAIL2_END26 on every axis: one
pair at one fixed TOP26 state (one full cycle below
the TOP25 state), and only the range j ≥ 1352522285805 in
TOP25 parameters — the whole range
448515424902 ≤ j ≤ 1352522285804 is proved. The core's range
shrank from [448515424902, ∞) to [1352522285805, ∞); the band
width grew again (448515424901 → 904006860903).
Stated plainly: **TAIL2_END26 does NOT fall outright
in Phase 72 — it is PROVED for
448515424902 ≤ j ≤ 1352522285804 and reduced, above that, to
TAIL2_END27**: via **`TAIL2_END26_of72`** and
**`ESC_ERA_LAW_72`**, and Loop.v Part 4ag's
**`ESC_ITER_BIG8_72` / `ESC_ITER_BIG8_72_step`**,
**H_LOOP's ESC side now rests on TAIL2_END27
alone**. The reduction chain CASCADE_LANDING →
CASCADE_STAGE4_BIG → CASCADE_STAGE4_TAIL →
TAIL2_BIG → TAIL2_END → TAIL2_END2 → TAIL2_END3 →
TAIL2_END4 → TAIL2_END5 → TAIL2_END6 → TAIL2_END7
→ TAIL2_END8 → TAIL2_END9 → TAIL2_END10 →
TAIL2_END11 → TAIL2_END12 → TAIL2_END13 →
TAIL2_END14 → TAIL2_END15 → TAIL2_END16 → TAIL2_END17
→ TAIL2_END18 → TAIL2_END19 → TAIL2_END20 → TAIL2_END21
→ TAIL2_END22 → TAIL2_END23 → TAIL2_END24 → TAIL2_END25
→ TAIL2_END26 → TAIL2_END27
is fully mechanised. No F-27: every Phase 72
closing statement was machine-tested before
mechanisation, and the fence statements (and the
band edge) were machine-tested at classify
granularity (see the fix-up note).

**Mechanised (new files Grind40.v, Grind40a.v,
Grind40ab.v, Grind40c1–c15.v, Grind40e1–e269.v,
Grind40g1–g233.v, Grind40h.v, Grind40j.v, Grind40l.v,
Grind40m.v, Grind40m1–m44.v, Grind40n.v,
Grind40o.v, Grind40p.v, Grind40rep.v, Grind40s.v —
573 files; Loop.v 2891 lines).**
`CASCADE72` (as the composition of the 366
sub-lemmas `CASCADE72a`–`CASCADE72nb`),
`TOP72_TO_TOP26`, `TOP72_2`, `TOP72_4`, `TOP72_6`,
`TOP72_BAND`, the Definition `TAIL2_END27`,
`TAIL2_END26_of72`, `ESC_ERA_LAW_72`; Loop.v
Part 4ag adds `ESC_ITER_BIG8_72` /
`ESC_ITER_BIG8_72_step`.
Full clean rebuild of all **2281**
files passes (fresh copy `rebuild72/`; every file's
accepted build is untuned; all 2281 .vo
byte-identical to the working tree); the Phase 72 files' own 7
audits
and Loop.v's 61 audits report "Closed under the
global context" (399 closed audits across
all 2281 build logs, no Axioms sections); no
Admitted / Axiom / Parameter in the 330407 lines
of .v sources. The checkpointed phase10
background run was not disturbed (read-only
checks only; its checkpoint/log timestamps
remain 2026-11-24), and neither were the Phase 56
slice queues; the Phase 58 queues were stopped
by hand for the Phase 72 compiles and the clean
rebuild — and relaunched after the rebuild
completed (driver log `phase58-work/queues-driver.log`; the
queues' checkpoints persist on disk, the same
stop-for-compiles pattern Phases 58-71 used).

**Phase 72 fix-up note.** The Phase 68/69/70/71 lessons
were applied from the start — CASCADE72 split
into 366 sub-lemmas, the numeral identities
factored into `NUM72X*`, the repeat-list
identities as `REP72`, the factored S-forms and
closed side goals through pre-proved lemmas
(`S72f1`–`f3` / `S72a1` / `S72g1` / `S72g2` /
`S72h0`), the TOP26 front reusing Grind39h's
`S71h0` / `S71g1` / `S71g2`, Grind39a's
`NUM71h` / `NUM71b` / `NUM71i'` and Grind39ab's
`NUM71a` verbatim, every S-identity stated in
**atom form** from the start (the five
`NUM72b` / `NUM72e'` / `NUM72f'` / `NUM72i'` /
`NUM72j'` among them), and the **Horner route**
throughout for the `Grind40c*` div/mod
certificates, the `NUM72X` identities, the `S72r`
singletons, the `P72` premises and the segment
files' `closearith`; `TOP72_BAND`'s bound is
stated as `j ≤ (904006860901 + 2)`, not the folded
numeral, keeping kernel conversions syntactic.
The front's TUP2_1 step passes the predecessor
literal 448515424897 — exactly the pattern
`TOP71_TO_TOP25` used — and every conversion stays
syntactic. Phase 72 is a NON-carry phase for the
`NUM72a` summand decomposition
(ms = 452003430448 mod 2^20 = 65584, and
2·ms + 4 = 131172 = (904006860900 mod 2^20) exactly),
so the generator's plain `E72a2` route applied and
`Grind40ab` compiled without incident — the
Phase 71 carry fix was carried over in the
generator but never exercised. The Phase 70
tail-generator lesson was applied structurally:
the tail files use DISTINCT
`hGRIND_even` parameter tokens (`@T71@` for the
TOP25 front, value 224257712447; `@T72@` for the
TOP26 closings, value 452003430448), the front
parameter definition is written by a dedicated
adapter pair, and before compiling, every `hGRIND_even`
literal in the generated files was pinned against
the premise lemmas (`S71g1` / `S71g2` in
Grind39h.v for the front; `S72g1` / `S72g2` in
Grind40h.v for the closings) and a stale-literal
sweep over all Grind40 files came back empty —
no Grind40 tail file was OOM-killed. This phase
had NO generator or adapter slip at all: every
adapter and generator ran clean on its first run,
and the pre-compile md5 sweep against the
pre-generation baseline proved that zero
pre-existing canonical files were overwritten
(573 additions only). Two adapter robustness
deltas were added over Phase 71's adapters: the
`T71` definition block in `write_tail72b.py` is
inserted through a placeholder pair placed first
and last among the rename pairs, so no later
rename can rewrite its pinning comment (the
Phase 71 block's comment had picked up a
mislabelled reference that way); and the tail-b /
tail-c docstrings are substituted after the
rename pairs, so the `Grind39` blanket rename
cannot rewrite the fresh docstrings' correct
Grind39 references. The cascade
itself had no generated-proof slip: CASCADE72
contains no DIPGRIND step with r = 1 and no
interior DIPDESC step, so the two Phase 69
generator branches for those cases were carried
over but never exercised; the cascade's only
unusual step is its last, a pop12 singleton at
counter 448515424900, discharged by the factored
`S72r` route like the other big singletons. The
clean rebuild's driver was killed three times by
service restarts (after Grind28w, at Grind35e26
and at Grind38g50) and relaunched each time; the
resumable skip-existing driver completed with
all 2281 files at rc = 0 (one interim liveness
check false-positived by matching the checking
shell's own command line; the deaths were
confirmed with a bracket-pattern process check
before relaunching). The phase's
granularity deviations are the standing ones,
stated plainly: the band
edge: the primitive walker from `TOP26(904006860901, 2)`
materialises the `SP(448515424898)` run as a
~904G-pair tuple list and OOM-kills in this cell;
the band-edge final was therefore verified at
classify granularity with the validated RLE
stepper — the walk sTUP, `hGRIND_even` 452003430448,
TUP2_1, TDN, sTUP, `CLEANG_even` 904006860899,
TRANS2_1, pop12 lands exactly on
`HB [904006860901; 658375001412; TOP26F] 1808013721806 1 5 []`
— the same carry-over argument as the fence
(every classify step is a proved segment, so
occurrence carries over). The fence was verified
at classify granularity as in Phases 61–71; its
third test point is 2712020582709 = 3 × 904006860903,
chosen outside
this phase's band (j26 ≤ 904006860901).

**Phase 73 (2026-12-01): the TOP26 state's twenty-seventh
descent mechanised as a fixed parse; TAIL2_END27
proved for 904006860904 ≤ j ≤ 2712020582712 and reduced to
the TOP27-state core TAIL2_END28.** Phase 72 left
the core TAIL2_END27 — the TOP26 totality at
r26 = 2j, j ≥ 904006860904, where the GRIND27 pair
(r26 − 6, 2) at counter 904006860900 exceeds the
`CLEANG_even` floor r26 ≤ 1808013721806 and the rounds
take the DIPDESC boundary a twenty-seventh time. Phase 73
traces that twenty-seventh descent in the new harness
`rocq/hsim73.py` (the RLE stepper first validated
by exact reproduction of the Phase 59–72 chains
— 70824 steps in total across the fourteen phases,
0 mismatches; the classified chains at
(904006860904, 2) and (904006860904, 3) are 25 steps each
to the era landing and identical modulo the β tail
over steps 1..23 (the front plus all 17 cascade
steps; the two closing steps are β-dependent by
design — TRANS2_1 then pop12 (β − 1)) — the parse is
(j, β)-uniform; the
TOP27 finals asserted verbatim at seven (j27, β)
points — all seven walked primitively; the
band edge j27 = 1808013721807,
A = 3616027443618 at classify granularity (see the fix-up
note); the twenty-eighth fence — the GRIND28 state
and the DIPGRIND (1808013721806, r27 − 3616027443618)
landing — asserted at j27 = 1808013721810 /
1808013721811 / 5424041165427 at classify granularity;
a primitive-step audit. NO span-sliced walk queues
were built this phase (the Phase 56/57/58 queues'
remainders are still open; the assembled evidence
is in `build-logs-73/hsim73-parts-summary.txt`. The
mechanisation below does not depend on those
queues: every CASCADE73 step statement was fixed
by the chains at β = 2 and β = 3 before generation,
and the files are kernel-verified) and finds the
twenty-seventh descent is again a **fixed parse,
uniform in (j, β)** — a **much shorter** one this time
(17 steps, against CASCADE72's 9933; among the shortest
fixed parses of the series, cf. CASCADE65's and
CASCADE63's 17):

- **TOP73_TO_TOP27**: TOP26's front (sTUP +
  `hGRIND_even` 452003430448 + TUP2_1 + TDN + sTUP —
  the Phase 72 front verbatim, reusing Grind40h's
  `S72h0` / `S72g1` / `S72g2`, Grind40a's
  `NUM72h` / `NUM72b` / `NUM72i'` and Grind40ab's
  `NUM72a`, plus the new `S73a1` and `S73f1`–`f3`)
  reaches GRIND27, and **DIPGRIND
  (904006860900, 2(j − 904006860903))** lands on the DIP27
  spine
  `HC [658375001412; 145941053091; 22294047517; 11347936802;
  5868482479; 3006963066; 245140838; 31687688; 13880557; 8471662;
  1060669; 174239; 104511; 17481; 12514; 2964; 523; 265; 14; 5]
  0 3 2 ((1, 2)^904006860900 ++ W)`,
  W = ((2(j − 904006860903), 2) :: (1, 1) ::
  (1, 2)^(β − 1)).
- **CASCADE73** (a fixed parse of **17 steps**;
  every frame and counter a literal; stated for an
  **arbitrary tail w**): sTUP (3), TDN (2), PX2A (2),
  pop12 (2), PUSH (1), DIPGRIND (1), `hGRIND` (1),
  POP (1), `hGRIND_even` (1), TUP2_1 (1),
  CLEANG_even (1) and TRANS2_1 (1) — again
  **no interior DIPDESC step and no DIPGRIND step
  with r = 1**, so both of the generator's Phase 69
  special branches (the interior-DIPDESC emission
  and the r = 1 merge-gap bridge) go unused this
  phase; the two pop12 singletons
  (n = 145941053091 and n = 904006860902) are
  discharged by the factored `S73r` route, and
  the last of them lands on TOP27;
  the frame **shrinks to 19 blocks** (after Phase 59's
  11 → 9 shrink, Phase 60's 9 → 9 standstill,
  Phase 61's 9 → 13 growth, Phase 62's 13 → 13
  standstill, Phase 63's 13 → 12 shrink,
  Phase 64's 12 → 13 growth, Phase 65's
  13 → 12 shrink, Phase 66's 12 → 16 growth,
  Phase 67's 16 → 13 shrink, Phase 68's 13 → 17
  growth, Phase 69's 17 → 17 standstill,
  Phase 70's 17 → 21 growth, Phase 71's 21 → 16
  shrink, Phase 72's 16 → 20 growth and Phase 73's
  20 → 19 shrink) — landing at the **TOP27 state**
  `HB [314176153701; 157288989893; 5868482479;
  3006963066; 245140838; 31687688; 13880557; 8471662;
  1060669; 174239; 104511; 17481; 12514; 2964; 523; 265; 14; 5]
  1270499756129 1 1808013721807 W`.
- **TOP27 closes by the size of r27 = 2(j −
  904006860903)**: r27 = 2 (**TOP73_2**: TRANS2_1 +
  CASCADE_POPFIN, A = 1808013721807 + β); r27 = 4
  (**TOP73_4**: TUP + `hGRIND_even` 904006860901 +
  TRANS2_2 + CASCADE_POPFIN, A = β + 2); r27 = 6
  (**TOP73_6**: TUP + `hGRIND_even` 904006860901 +
  TUP2_1 + TDN + TRANS2_1 + CASCADE_POPFIN,
  A = β + 4); and band 27, 8 ≤ r27 ≤ 3616027443618
  (**TOP73_BAND**, r27 = 2j27, 4 ≤ j27 ≤
  (1808013721807 + 2): sTUP + `hGRIND_even` 904006860901 +
  TUP2_1 + TDN + sTUP
  onto GRIND28, then `CLEANG_even` at counter
  1808013721806 — the floor (r27 − 8)/2 + 1 ≤ 1808013721806
  is exactly r27 ≤ 3616027443618 — then TRANS2_1 +
  CASCADE_POPFIN, A = r27 + β − 2).
- **The twenty-eighth fence**: at r27 ≥ 3616027443620
  (j27 ≥ 1808013721810; TOP26 parameter j ≥ 2712020582713)
  the pair (r27 − 6, 2) at counter 1808013721806 again
  exceeds the floor and the rounds take the
  DIPDESC boundary a twenty-eighth time; hsim73.py
  asserts the GRIND28 state and the twenty-eighth
  DIPGRIND landing there. The twenty-eighth descent
  is again expected to be a new cascade with
  different constants — the bands remain finite
  parses, not a cycle induction (the Phase 38
  strategic verdict, holding).

It is smaller than TAIL2_END27 on every axis: one
pair at one fixed TOP27 state (one full cycle below
the TOP26 state), and only the range j ≥ 2712020582713 in
TOP26 parameters — the whole range
904006860904 ≤ j ≤ 2712020582712 is proved. The core's range
shrank from [904006860904, ∞) to [2712020582713, ∞); the band
width grew again (904006860903 → 1808013721809).
Stated plainly: **TAIL2_END27 does NOT fall outright
in Phase 73 — it is PROVED for
904006860904 ≤ j ≤ 2712020582712 and reduced, above that, to
TAIL2_END28**: via **`TAIL2_END27_of73`** and
**`ESC_ERA_LAW_73`**, and Loop.v Part 4ah's
**`ESC_ITER_BIG8_73` / `ESC_ITER_BIG8_73_step`**,
**H_LOOP's ESC side now rests on TAIL2_END28
alone**. The reduction chain CASCADE_LANDING →
CASCADE_STAGE4_BIG → CASCADE_STAGE4_TAIL →
TAIL2_BIG → TAIL2_END → TAIL2_END2 → TAIL2_END3 →
TAIL2_END4 → TAIL2_END5 → TAIL2_END6 → TAIL2_END7
→ TAIL2_END8 → TAIL2_END9 → TAIL2_END10 →
TAIL2_END11 → TAIL2_END12 → TAIL2_END13 →
TAIL2_END14 → TAIL2_END15 → TAIL2_END16 → TAIL2_END17
→ TAIL2_END18 → TAIL2_END19 → TAIL2_END20 → TAIL2_END21
→ TAIL2_END22 → TAIL2_END23 → TAIL2_END24 → TAIL2_END25
→ TAIL2_END26 → TAIL2_END27 → TAIL2_END28
is fully mechanised. No F-28: every Phase 73
closing statement was machine-tested before
mechanisation, and the fence statements (and the
band edge) were machine-tested at classify
granularity (see the fix-up note).

**Mechanised (new files Grind41.v, Grind41a.v,
Grind41ab.v, Grind41c1–c15.v, Grind41e1–e21.v,
Grind41g1–g2.v, Grind41h.v, Grind41j.v, Grind41l.v,
Grind41m.v, Grind41m1–m4.v, Grind41n.v,
Grind41o.v, Grind41p.v, Grind41rep.v, Grind41s.v —
54 files; Loop.v 2954 lines).**
`CASCADE73` (as the composition of the 2
sub-lemmas `CASCADE73a`–`CASCADE73b`),
`TOP73_TO_TOP27`, `TOP73_2`, `TOP73_4`, `TOP73_6`,
`TOP73_BAND`, the Definition `TAIL2_END28`,
`TAIL2_END27_of73`, `ESC_ERA_LAW_73`; Loop.v
Part 4ah adds `ESC_ITER_BIG8_73` /
`ESC_ITER_BIG8_73_step`.
Full clean rebuild of all **2335**
files passes (fresh copy `rebuild73/`; every file's
accepted build is untuned; all 2335 .vo
byte-identical to the working tree (Std.vo via the standing working-tree recompile)); the Phase 73 files' own 7
audits
and Loop.v's 61 audits report "Closed under the
global context" (406 closed audits across
all 2335 build logs, no Axioms sections); no
Admitted / Axiom / Parameter in the 332583 lines
of .v sources. The checkpointed phase10
background run was not disturbed (read-only
checks only; its checkpoint/log timestamps
remain 2026-11-24), and neither were the Phase 56
slice queues; the Phase 58 queues were stopped
by hand for the Phase 73 compiles and the clean
rebuild — and relaunched after the rebuild
completed (driver log `phase58-work/queues-driver.log`; the
queues' checkpoints persist on disk, the same
stop-for-compiles pattern Phases 58-72 used).

**Phase 73 fix-up note.** The Phase 68/69/70/71/72 lessons
were applied from the start — CASCADE73 split
into 2 sub-lemmas, the numeral identities
factored into `NUM73X*`, the repeat-list
identities as `REP73`, the factored S-forms and
closed side goals through pre-proved lemmas
(`S73f1`–`f3` / `S73a1` / `S73g1` / `S73g2` /
`S73h0`), the TOP27 front reusing Grind40h's
`S72h0` / `S72g1` / `S72g2`, Grind40a's
`NUM72h` / `NUM72b` / `NUM72i'` and Grind40ab's
`NUM72a` verbatim, every S-identity stated in
**atom form** from the start (the five
`NUM73b` / `NUM73e'` / `NUM73f'` / `NUM73i'` /
`NUM73j'` among them), and the **Horner route**
throughout for the `Grind41c*` div/mod
certificates, the `NUM73X` identities, the `S73r`
singletons, the `P73` premises and the segment
files' `closearith`; `TOP73_BAND`'s bound is
stated as `j ≤ (1808013721807 + 2)`, not the folded
numeral, keeping kernel conversions syntactic.
The front's TUP2_1 step passes the predecessor
literal 904006860899 — exactly the pattern
`TOP72_TO_TOP26` used — and every conversion stays
syntactic. Phase 73 is a NON-carry phase for the
`NUM73a` summand decomposition
(ms = 904006860901 mod 2^20 = 131173, and
2·ms + 4 = 262350 = (1808013721806 mod 2^20) exactly),
so the generator's plain `E73a2` route applied and
`Grind41ab` compiled without incident — the
Phase 71 carry fix was carried over in the
generator but never exercised. The Phase 70
tail-generator lesson was applied structurally:
the tail files use DISTINCT
`hGRIND_even` parameter tokens (`@T72@` for the
TOP26 front, value 452003430448; `@T73@` for the
TOP27 closings, value 904006860901), the front
parameter definition is written by a dedicated
adapter pair, and before compiling, every `hGRIND_even`
literal in the generated files was pinned against
the premise lemmas (`S72g1` / `S72g2` in
Grind40h.v for the front; `S73g1` / `S73g2` in
Grind41h.v for the closings) and a stale-literal
sweep over all Grind41 files came back empty —
no Grind41 tail file was OOM-killed. This phase
had NO generator or adapter slip at all: every
adapter and generator ran clean on its first run,
the working-tree compile of all 54 Grind41 files
and Loop.v passed on the first run, and the
pre-compile md5 sweep against the
pre-generation baseline proved that zero
pre-existing canonical files were overwritten
(54 additions only). The clean rebuild's driver was killed three times by service restarts (at 89, 915 and 2159 files) and relaunched each time; the resumable skip-existing driver completed with all 2335 files at rc = 0.
The cascade
itself had no generated-proof slip: CASCADE73
contains no DIPGRIND step with r = 1 and no
interior DIPDESC step, so the two Phase 69
generator branches for those cases were carried
over but never exercised; the cascade's only
unusual steps are its two pop12 singletons
(n = 145941053091 and n = 904006860902), discharged
by the factored `S73r` route like the other big
singletons. The phase's
granularity deviations are the standing ones,
stated plainly: the band
edge: the primitive walker from `TOP27(1808013721809, 2)`
materialises the `SP(1808013721806)` run as a
~1.8T-pair tuple list and OOM-kills in this cell;
the band-edge final was therefore verified at
classify granularity with the validated RLE
stepper — the walk sTUP, `hGRIND_even` 904006860901,
TUP2_1, TDN, sTUP, `CLEANG_even` 1808013721805,
TRANS2_1, pop12 lands exactly on
`HB [1808013721807; 1270499756129; TOP27F] 3616027443618 1 5 []`
— the same carry-over argument as the fence
(every classify step is a proved segment, so
occurrence carries over). The fence was verified
at classify granularity as in Phases 61–72; its
third test point is 5424041165427 = 3 × 1808013721809,
chosen outside
this phase's band (j27 ≤ 1808013721809).
**Phase 74 (2026-12-01): the TOP27 state's twenty-eighth
descent mechanised as a fixed parse; TAIL2_END28
proved for 1808013721810 ≤ j ≤ 6066188614154 and reduced to
the TOP28-state core TAIL2_END29.** Phase 73 left
the core TAIL2_END28 — the TOP27 totality at
r27 = 2j, j ≥ 1808013721810, where the GRIND28 pair
(r27 − 6, 2) at counter 1808013721806 exceeds the
`CLEANG_even` floor r27 ≤ 3616027443618 and the rounds
take the DIPDESC boundary a twenty-eighth time. Phase 74
traces that twenty-eighth descent in the new harness
`rocq/hsim74.py` (the RLE stepper first validated
by exact reproduction of the Phase 59–73 chains
— 70874 steps in total across the fifteen phases,
0 mismatches; the classified chains at
(1808013721810, 2) and (1808013721810, 3) are 7076 steps each
to the era landing and identical modulo the β tail
over steps 1..7074 (the front plus all 7068 cascade
steps; the two closing steps are β-dependent by
design — TRANS2_1 then pop12 (β − 1)) — the parse is
(j, β)-uniform; the
TOP28 finals asserted verbatim at seven (j28, β)
points — all seven walked primitively; the
band edge j28 = 4258174892345,
A = 8516349784690 at classify granularity (see the fix-up
note); the twenty-ninth fence — the GRIND29 state
and the DIPGRIND (1808013721806, r28 − 8516349784690)
landing — asserted at j28 = 4258174892346 /
4258174892347 / 12774524677035 at classify granularity;
a primitive-step audit. NO span-sliced walk queues
were built this phase (the Phase 56/57/58 queues'
remainders are still open; the assembled evidence
is in `build-logs-74/hsim74-parts-summary.txt`. The
mechanisation below does not depend on those
queues: every CASCADE74 step statement was fixed
by the chains at β = 2 and β = 3 before generation,
and the files are kernel-verified) and finds the
twenty-eighth descent is again a **fixed parse,
uniform in (j, β)** — a **long** one this time
(7068 steps, against CASCADE73's 17; second only to
CASCADE72's 9933 in the series):

- **TOP74_TO_TOP28**: TOP27's front (sTUP +
  `hGRIND_even` 904006860901 + TUP2_1 + TDN + sTUP —
  the Phase 73 front verbatim, reusing Grind41h's
  `S73h0` / `S73g1` / `S73g2`, Grind41a's
  `NUM73h` / `NUM73b` / `NUM73i'` and Grind41ab's
  `NUM73a`, plus the new `S74a1` and `S74f1`–`f3`)
  reaches GRIND28, and **DIPGRIND
  (1808013721806, 2(j − 1808013721809))** lands on the DIP28
  spine
  `HC [1270499756129; 314176153701; 157288989893;
  5868482479; 3006963066; 245140838; 31687688; 13880557; 8471662;
  1060669; 174239; 104511; 17481; 12514; 2964; 523; 265; 14; 5]
  0 3 2 ((1, 2)^1808013721806 ++ W)`,
  W = ((2(j − 1808013721809), 2) :: (1, 1) ::
  (1, 2)^(β − 1)).
- **CASCADE74** (a fixed parse of **7068 steps**;
  every frame and counter a literal; stated for an
  **arbitrary tail w**): sTUP (1590), TDN (1021),
  pop12 (916), DIPGRIND (695), TUP2_1 (559),
  `hGRIND_even` (453), PUSH (390), PX2A (312),
  POP (258), TRANS2_1 (189), PUSHX (153),
  CLEANG_even (137), CLEANG_odd (116), PX2Bgen (87),
  PX2B0 (87), PX2A0 (57), `hGRIND` (39) and
  TRANS2_2 (9) — again
  **no interior DIPDESC step and no DIPGRIND step
  with r = 1** (the smallest DIPGRIND r is 2), so both of the generator's Phase 69
  special branches (the interior-DIPDESC emission
  and the r = 1 merge-gap bridge) go unused this
  phase; the last step is the pop12 singleton
  (n = 1808013721808), discharged by the factored `S74r` route, and
  it lands on TOP28;
  the frame **shrinks to 18 blocks** (after Phase 59's
  11 → 9 shrink, Phase 60's 9 → 9 standstill,
  Phase 61's 9 → 13 growth, Phase 62's 13 → 13
  standstill, Phase 63's 13 → 12 shrink,
  Phase 64's 12 → 13 growth, Phase 65's
  13 → 12 shrink, Phase 66's 12 → 16 growth,
  Phase 67's 16 → 13 shrink, Phase 68's 13 → 17
  growth, Phase 69's 17 → 17 standstill,
  Phase 70's 17 → 21 growth, Phase 71's 21 → 16
  shrink, Phase 72's 16 → 20 growth, Phase 73's
  20 → 19 shrink and Phase 74's 19 → 18 shrink) — landing at the **TOP28 state**
  `HB [365382682191; 33216218060; 5775072811;
  970205085; 143429394; 17561407; 3241267; 1809749; 382963;
  217353; 55727; 29546; 2788; 481; 91; 57; 5]
  2511496264362 1 4258174892343 W`.
- **TOP28 closes by the size of r28 = 2(j −
  1808013721809)**: r28 = 2 (**TOP74_2**: TRANS2_1 +
  CASCADE_POPFIN, A = 4258174892343 + β); r28 = 4
  (**TOP74_4**: TUP + `hGRIND_even` 2129087446169 +
  TRANS2_2 + CASCADE_POPFIN, A = β + 2); r28 = 6
  (**TOP74_6**: TUP + `hGRIND_even` 2129087446169 +
  TUP2_1 + TDN + TRANS2_1 + CASCADE_POPFIN,
  A = β + 4); and band 28, 8 ≤ r28 ≤ 8516349784690
  (**TOP74_BAND**, r28 = 2j28, 4 ≤ j28 ≤
  (4258174892343 + 2): sTUP + `hGRIND_even` 2129087446169 +
  TUP2_1 + TDN + sTUP
  onto GRIND29, then `CLEANG_even` at counter
  1808013721806 — the floor (r28 − 8)/2 + 1 ≤ 1808013721806
  is exactly r28 ≤ 8516349784690 — then TRANS2_1 +
  CASCADE_POPFIN, A = r28 + β − 2).
- **The twenty-ninth fence**: at r28 ≥ 8516349784692
  (j28 ≥ 4258174892346; TOP27 parameter j ≥ 6066188614155)
  the pair (r28 − 6, 2) at counter 1808013721806 again
  exceeds the floor and the rounds take the
  DIPDESC boundary a twenty-ninth time; hsim74.py
  asserts the GRIND29 state and the twenty-ninth
  DIPGRIND landing there. The twenty-ninth descent
  is again expected to be a new cascade with
  different constants — the bands remain finite
  parses, not a cycle induction (the Phase 38
  strategic verdict, holding).

It is smaller than TAIL2_END28 on every axis: one
pair at one fixed TOP28 state (one full cycle below
the TOP27 state), and only the range j ≥ 6066188614155 in
TOP27 parameters — the whole range
1808013721810 ≤ j ≤ 6066188614154 is proved. The core's range
shrank from [1808013721810, ∞) to [6066188614155, ∞); the band
width grew again (1808013721809 → 4258174892345).
Stated plainly: **TAIL2_END28 does NOT fall outright
in Phase 74 — it is PROVED for
1808013721810 ≤ j ≤ 6066188614154 and reduced, above that, to
TAIL2_END29**: via **`TAIL2_END28_of74`** and
**`ESC_ERA_LAW_74`**, and Loop.v Part 4ai's
**`ESC_ITER_BIG8_74` / `ESC_ITER_BIG8_74_step`**,
**H_LOOP's ESC side now rests on TAIL2_END29
alone**. The reduction chain CASCADE_LANDING →
CASCADE_STAGE4_BIG → CASCADE_STAGE4_TAIL →
TAIL2_BIG → TAIL2_END → TAIL2_END2 → TAIL2_END3 →
TAIL2_END4 → TAIL2_END5 → TAIL2_END6 → TAIL2_END7
→ TAIL2_END8 → TAIL2_END9 → TAIL2_END10 →
TAIL2_END11 → TAIL2_END12 → TAIL2_END13 →
TAIL2_END14 → TAIL2_END15 → TAIL2_END16 → TAIL2_END17
→ TAIL2_END18 → TAIL2_END19 → TAIL2_END20 → TAIL2_END21
→ TAIL2_END22 → TAIL2_END23 → TAIL2_END24 → TAIL2_END25
→ TAIL2_END26 → TAIL2_END27 → TAIL2_END28 → TAIL2_END29
is fully mechanised. No F-29: every Phase 74
closing statement was machine-tested before
mechanisation, and the fence statements (and the
band edge) were machine-tested at classify
granularity (see the fix-up note).

**Mechanised (new files Grind42.v, Grind42a.v,
Grind42ab.v, Grind42c1–c15.v, Grind42e1–e270.v,
Grind42g1–g175.v, Grind42h.v, Grind42j.v, Grind42l.v,
Grind42m.v, Grind42m1–m46.v, Grind42n.v,
Grind42o.v, Grind42p.v, Grind42rep.v, Grind42s.v —
518 files; Loop.v 3017 lines).**
`CASCADE74` (as the composition of the 269
sub-lemmas `CASCADE74a`–`CASCADE74ji`),
`TOP74_TO_TOP28`, `TOP74_2`, `TOP74_4`, `TOP74_6`,
`TOP74_BAND`, the Definition `TAIL2_END29`,
`TAIL2_END28_of74`, `ESC_ERA_LAW_74`; Loop.v
Part 4ai adds `ESC_ITER_BIG8_74` /
`ESC_ITER_BIG8_74_step`.
Full clean rebuild of all **2853**
files passes (fresh copy `rebuild74/`; every file's
accepted build is untuned; all 2853 .vo
byte-identical to the working tree (Std.vo via the standing working-tree recompile)); the Phase 74 files' own 7
audits
and Loop.v's 61 audits report "Closed under the
global context" (413 closed audits across
all 2853 build logs, no Axioms sections); no
Admitted / Axiom / Parameter in the 390046 lines
of .v sources. The checkpointed phase10
background run was not disturbed (read-only
checks only; its checkpoint/log timestamps
remain 2026-11-24), and neither were the Phase 56
slice queues; the Phase 58 queues were stopped
by hand for the Phase 74 compiles and the clean
rebuild — and relaunched after the rebuild
completed (driver log `phase58-work/queues-driver.log`; the
queues' checkpoints persist on disk, the same
stop-for-compiles pattern Phases 58-73 used).

**Phase 74 fix-up note.** The Phase 68/69/70/71/72/73 lessons
were applied from the start — CASCADE74 split
into 269 sub-lemmas, the numeral identities
factored into `NUM74X*`, the repeat-list
identities as `REP74`, the factored S-forms and
closed side goals through pre-proved lemmas
(`S74f1`–`f3` / `S74a1` / `S74g1` / `S74g2` /
`S74h0`), the TOP28 front reusing Grind41h's
`S73h0` / `S73g1` / `S73g2`, Grind41a's
`NUM73h` / `NUM73b` / `NUM73i'` and Grind41ab's
`NUM73a` verbatim, every S-identity stated in
**atom form** from the start (the five
`NUM74b` / `NUM74e'` / `NUM74f'` / `NUM74i'` /
`NUM74j'` among them), and the **Horner route**
throughout for the `Grind42c*` div/mod
certificates, the `NUM74X` identities, the `S74r`
singletons, the `P74` premises and the segment
files' `closearith`; `TOP74_BAND`'s bound is
stated as `j ≤ (4258174892343 + 2)`, not the folded
numeral, keeping kernel conversions syntactic.
The front's TUP2_1 step passes the predecessor
literal 1808013721805 — exactly the pattern
`TOP73_TO_TOP27` used — and every conversion stays
syntactic. Phase 74 is a NON-carry phase for the
`NUM74a` summand decomposition
(ms = 2129087446169 mod 2^20 = 15513, and
2·ms + 4 = 31030 = (4258174892342 mod 2^20) exactly),
so the generator's plain `E74a2` route applied and
`Grind42ab` compiled without incident — the
Phase 71 carry fix was carried over in the
generator but never exercised. The Phase 70
tail-generator lesson was applied structurally:
the tail files use DISTINCT
`hGRIND_even` parameter tokens (`@T73@` for the
TOP27 front, value 904006860901; `@T74@` for the
TOP28 closings, value 2129087446169), the front
parameter definition is written by a dedicated
adapter pair, and before compiling, every `hGRIND_even`
literal in the generated files was pinned against
the premise lemmas (`S73g1` / `S73g2` in
Grind41h.v for the front; `S74g1` / `S74g2` in
Grind42h.v for the closings) and a stale-literal
sweep over all Grind42 files came back empty —
no Grind42 tail file was OOM-killed. This phase
had three slips, all caught before or at first
compile and none touching a proved statement:
(i) the first `rebuild74-order.txt` sorted the
`Grind42g*` segment files lexicographically
(g1, g10, g100, …); the g segments form a Require
chain (g10 needs g9's .vo), so the working-tree
compile stopped at Grind42g10 after 339 files —
the order was fixed to the Phase 72 arrangement
(numeric order for the g segments and the
m-chunks, lexicographic only for the independent
c*/e* files; same 2853 entries) and the compile
resumed, skipping the 339 finished files;
(ii) the first Loop.v Part 4ai patch wrote
`ESC_ITER_BIG8_74` in a shorthand form
(`TAIL2_END29 -> ESC_ITER_BIG8`), which is
ill-typed — `ESC_ITER_BIG8` is a lemma whose
statement is a Pi-type over `CASCADE_LANDING`,
not a Prop — so Loop.v failed at that line after
all 518 Grind42 files had compiled; Part 4ai was
rewritten in Part 4ah's exact expanded form
(the full `forall M beta` statement via PASS +
`esc_bridge` + `ESC_ERA_LAW_74` + `run_trans_sim`,
plus the `_step` lemma) and Loop.v then compiled
clean;
(iii) the first generated gen74.py carried a
docstring splice slip from its adapter (a missing
closing triple-quote), caught as a SyntaxError
before any file was generated and fixed in the
adapter. A service restart also killed the
first working-tree compile run at Grind42g144;
the resumable skip-existing script was relaunched
and completed. The pre-compile md5 sweep against the
pre-generation baseline proved that zero
pre-existing canonical files were overwritten
(518 additions only). The clean rebuild's driver was killed three times by service restarts (at 83, 1169 and 2113 files) and relaunched each time; the resumable skip-existing driver completed with all 2853 files at rc = 0. The cascade
itself had no generated-proof slip: CASCADE74
contains no DIPGRIND step with r = 1 and no
interior DIPDESC step, so the two Phase 69
generator branches for those cases were carried
over but never exercised; the cascade's only
unusual step is its final pop12 singleton
(n = 1808013721808), discharged
by the factored `S74r` route like the other big
singletons. The phase's
granularity deviations are the standing ones,
stated plainly: the band
edge: the primitive walker from `TOP28(4258174892345, 2)`
materialises the `SP(1808013721806)` run as a
~1.8T-pair tuple list and OOM-kills in this cell;
the band-edge final was therefore verified at
classify granularity with the validated RLE
stepper — the walk sTUP, `hGRIND_even` 2129087446169,
TUP2_1, TDN, sTUP, `CLEANG_even` 4258174892341,
TRANS2_1, pop12 lands exactly on
`HB [4258174892343; 2511496264362; TOP28F] 8516349784690 1 5 []`
— the same carry-over argument as the fence
(every classify step is a proved segment, so
occurrence carries over). The fence was verified
at classify granularity as in Phases 61–73; its
third test point is 12774524677035 = 3 × 4258174892345,
chosen outside
this phase's band (j28 ≤ 4258174892345).

## Phase 75 — the twenty-ninth descent: TAIL2_END29 modulo TAIL2_END30

Phase 75 discharges the Phase 74 residual.  The Python harness
`rocq/hsim75.py` (generated by the same RLE-classifier pipeline)
first re-verified the whole descent machinery at the new scale:
the RLE stepper reproduced the Phase 59–74 classified chains
exactly (85,026 steps in total, 0 mismatches), and the two chains
at the TOP28 entry (j, β) = (4258174892346, 2) and
(4258174892346, 3) run for 18,403 classified steps to the era
landing and are identical modulo the β tail over steps 1..18401
(the front plus all 18,395 cascade steps), so the parse is
β-uniform.  The TOP29 finals were asserted verbatim at seven
points and walked primitively (Part 2, all PASS), and the
primitive-step audit of the machine rules passed (Part 4).  Two
honest deviations, both forced by scale and both the standing
practice since Phase 60: the band edge and the thirtieth fence
were walked at classify granularity only.  The band-edge
configuration carries the run SP(4258174892342) (≈ 4.26 × 10¹²
pairs); materialising it as a tuple list for the primitive
walker OOM-kills in this cell, so the band walk was performed
by the (independently validated) classifier, reproducing the
label path sTUP, hGRIND_even 4258174892343, TUP2_1, TDN, sTUP,
CLEANG_even 8516349784689, TRANS2_1, pop12 onto
A = 17032699569386 at the band edge j29 = 8516349784693, and the
same label path at the band-interior point (1000000, 3) with
CLEANG_even 999996.  The fence walk (the GRIND30 state and the
thirtieth DIPGRIND landing, at j29 = 8516349784694 /
8516349784695 / 25549049354079) was likewise performed at
classify granularity; its third test point
25549049354079 = 3 × 8516349784693 lies outside the band by
construction.  No span-sliced walk queues were built this
phase (the Phases 60–74 pattern): hsim75 Parts 1/1b/1c were
not executed, by design.

Characterisation of the twenty-ninth descent (all of it
machine-checked below).  From the TOP28 state, the front
(sTUP, hGRIND_even 2129087446169, TUP2_1, TDN, sTUP) reaches
GRIND29, the configuration HB [2511496264362; TOP28F]
4258174892342 3 2 W, and DIPGRIND (4258174892342, 2·j29)
descends onto the DIP29 spine at j29 = j − 4258174892345,
W = ((2·j29, 2), (1, 1)) + SP(β − 1).  From the spine the
walk follows a FIXED parse of **18,395 steps** — the longest
fixed parse of the series (CASCADE72: 9,933; CASCADE74:
7,068) — 529 sub-lemmas CASCADE75a–CASCADE75yt in the
generator's segmentation, with label histogram (β = 2 chain)
sTUP 4163, TDN 2660, pop12 2394, DIPGRIND 1800 (minimum
r = 2; no r = 1 step, so the Phase 69 merge-gap branch goes
unused), TUP2_1 1447, hGRIND_even 1164, PUSH 1022, PX2A 785,
POP 679, TRANS2_1 475, PUSHX 401, CLEANG_even 343,
CLEANG_odd 310, PX2Bgen 235, PX2B0 235, PX2A0 147, hGRIND 116,
TRANS2_2 17, DIPDESC 2.  Unlike Phases 73/74, CASCADE75
contains TWO interior DIPDESC steps, so the generator's
Phase 69 interior-DIPDESC branch is exercised this phase.
The last cascade step is a pop12 (4258174892344) landing on
the TOP29 state

  HB [1461530728775; 937880765119; 107243133895; 59996244101; 17718333323; 10183002231; 1891086269; 1127289338; 156095516; 51104429; 26268618; 1775501; 665763; 420911; 48259; 26097; 10405; 5572; 633; 103; 64; 5] 4577375063547 1 8516349784691 W,

whose frame GREW by five blocks against TOP28 (23 blocks
against 18 — after Phase 73's 20 → 19 shrink and Phase 74's
19 → 18 shrink, the frame grows again; the frame size is
data, not a trend).  Writing S29 = 4577375063547,
SH29 = 8516349784691 and T75 = (SH29 − 5)/2 = 4258174892343
(the TOP29 closings' hGRIND_even parameter, = SH28), the
TOP29 closings by r29 = 2·j29 are: r29 = 2 (TRANS2_1 +
POPFIN, A = SH29 + β); r29 = 4 (TUP + hGRIND_even
4258174892343 + TRANS2_2 + POPFIN, A = β + 2); r29 = 6 (TUP +
hGRIND_even 4258174892343 + TUP2_1 + TDN + TRANS2_1 + POPFIN,
A = β + 4); and the band 8 ≤ r29 ≤ 17032699569386
(TOP75_BAND, by CLEANG_even at counter 4258174892342,
A = r29 + β − 2).  Hence

**TAIL2_END29 is proved for 4258174892346 ≤ j ≤ 12774524677038**
(TOP28 parameters), via TAIL2_END29_of75 / ESC_ERA_LAW_75
(Grind43p.v) and Loop.v Part 4aj (ESC_ITER_BIG8_75).

At the thirtieth fence r29 ≥ 17032699569388 (j29 ≥
8516349784694; TOP28 parameter j ≥ 12774524677039) the walk
instead reaches the GRIND30 pair (r29 − 6, 2) at counter
4258174892342 and DIPGRIND (4258174892342,
r29 − 17032699569386) descends a thirtieth time onto the
DIP30 spine.  The new residual is TAIL2_END30 (Grind43p.v),
verbatim:

  forall j beta, 8516349784694 <= j -> 2 <= beta ->
  exists pb A, beta <= A /\
    hsteps (HB [1461530728775; 937880765119; 107243133895; 59996244101; 17718333323; 10183002231; 1891086269; 1127289338; 156095516; 51104429; 26268618; 1775501; 665763; 420911; 48259; 26097; 10405; 5572; 633; 103; 64; 5] 4577375063547 1 8516349784691
              ((2*j, 2)::(1,1)::repeat (1,2) (beta-1)) 1)
           (HB pb A 1 (2*beta+1) [] 1).

So after Phase 75, H_LOOP's ESC side rests on **TAIL2_END30
alone**; the other residuals are unchanged (settled B2 ≥ 37
fenced; ESC-landing prefixes at iterations ≥ 3; the
blank-tape → R segment outside H_LOOP proper).

Phase 75 is a NON-carry phase: with ms = T75 mod 2^20 =
31031, 2·ms + 4 = 62066 = (SH29 − 1) mod 2^20 exactly, so the
plain E75a2 route applies in Grind43ab.v (NUM75a:
8516349784690 = 2·4258174892343 + 4); the Phase 71 carry fix
is present in the generator but not exercised.  All big
arithmetic again goes through the Horner route; the
S-identities are in atom form from the start; the per-file
hGRIND_even tokens (@T74@ front / @T75@ closings) and the
pre-compile pinning sweep were applied as usual (front
literals 2129087446169 pinned by S74g1/S74g2 in Grind42h.v,
closings 4258174892343 by S75g1/S75g2 in Grind43h.v); the
pre-compile md5 sweep showed zero pre-existing canonical
files overwritten (additions only, plus the Loop.v patch).
Phase 75 incidents (none touches a proved statement): the
Phase 58 walk-queue stop initially self-matched its own
pkill pattern and SIGTERM'd the operator shell (recovered
by killing the queue PIDs directly); the beta = 3 chain
launch hit a shell path mishap but the chain file completed
and verified; two docstring-only rename pairs inherited
from the Phase 74 adapter had no occurrence in gen74.py
(whose docstring is replaced wholesale) and were dropped;
the working-tree compile driver was killed once by a
service restart (at Grind43g322) and the rebuild driver
five times (at 73, 906, 2074, 2685 and 3695 files) -- the
resumable skip-existing drivers completed every time.
The canonical file set is now 3,908 files, 532,142 lines,
with 420 closed audits, no Admitted/Axiom/Parameter
anywhere; the full clean rebuild (rebuild75) reproduces every
.vo byte-identically.

## Phase 76 — the thirtieth descent: TAIL2_END30 modulo TAIL2_END31

Phase 76 discharges the Phase 75 residual.  The Python harness
`rocq/hsim76.py` (generated by the same RLE-classifier pipeline)
first re-verified the whole descent machinery at the new scale:
the RLE stepper reproduced the Phase 59–75 classified chains
exactly (121,832 steps in total, 0 mismatches), and the two
chains at the TOP29 entry (j, β) = (8516349784694, 2) and
(8516349784694, 3) run for 8,239 classified steps to the era
landing and are identical modulo the β tail over steps 1..8237
(the front plus all 8,231 cascade steps), so the parse is
β-uniform.  The TOP30 finals were asserted verbatim at seven
points and walked primitively (Part 2, all PASS), and the
primitive-step audit of the machine rules passed (Part 4).  Two
honest deviations, both forced by scale and both the standing
practice since Phase 60: the band edge and the thirty-first
fence were walked at classify granularity only.  The
band-edge configuration carries the run SP(8516349784690)
(≈ 8.52 × 10¹² pairs); materialising it as a tuple list for
the primitive walker OOM-kills in this cell, so the band walk
was performed by the (independently validated) classifier,
reproducing the label path sTUP, hGRIND_even 9343506587688,
TUP2_1, TDN, sTUP, CLEANG_even 18687013175379, TRANS2_1, pop12
onto A = 37374026350766 at the band edge j30 = 18687013175383,
and the same label path at the band-interior point
(1000000, 3) with CLEANG_even 999996.  The fence walk (the
GRIND31 state and the thirty-first DIPGRIND landing, at
j30 = 18687013175384 / 18687013175385 / 56061039526149) was
likewise performed at classify granularity; its third test
point 56061039526149 = 3 × 18687013175383 lies outside the
band by construction.  No span-sliced walk queues were built
this phase (the Phases 60–75 pattern): hsim76 Parts 1/1b/1c
were not executed, by design.

Characterisation of the thirtieth descent (all of it
machine-checked below).  From the TOP29 state, the front
(sTUP, hGRIND_even 4258174892343, TUP2_1, TDN, sTUP) reaches
GRIND30, the configuration HB [4577375063547; TOP29F]
8516349784690 3 2 W, and DIPGRIND (8516349784690, 2·j30)
descends onto the DIP30 spine at j30 = j − 8516349784693,
W = ((2·j30, 2), (1, 1)) + SP(β − 1).  From the spine the
walk follows a FIXED parse of **8,231 steps** — 311
sub-lemmas CASCADE76a–CASCADE76kx in the generator's
segmentation, with label histogram (β = 2 chain) sTUP 1853,
TDN 1190, pop12 1070, DIPGRIND 806 (minimum r = 2; no r = 1
step, so the Phase 69 merge-gap branch goes unused),
TUP2_1 651, hGRIND_even 529, PUSH 455, PX2A 361, POP 305,
TRANS2_1 215, PUSHX 179, CLEANG_even 154, CLEANG_odd 140,
PX2Bgen 99, PX2B0 98, PX2A0 70, hGRIND 46, TRANS2_2 10.
Like Phases 73/74 (and unlike Phase 75), CASCADE76 contains
NO interior DIPDESC steps.  The last cascade step is a pop12
(8516349784692) landing on the TOP30 state

  HB [1959700014303; 325047868718; 54625962029; 7334756709; 4984960966; 738785132; 53365157; 10530727; 5292201; 1451615; 783327; 268955; 145038; 12518; 1604; 185; 122; 20; 0] 11684714049078 1 18687013175381 W,

whose frame SHRANK by three blocks against TOP29 (20 blocks
against 23 — after Phase 75's 18 → 23 growth, the frame
shrinks again; the frame size is data, not a trend).
Writing S30 = 11684714049078, SH30 = 18687013175381 and
T76 = (SH30 − 5)/2 = 9343506587688 (the TOP30 closings'
hGRIND_even parameter, = SH29), the TOP30 closings by
r30 = 2·j30 are: r30 = 2 (TRANS2_1 + POPFIN, A = SH30 + β);
r30 = 4 (TUP + hGRIND_even 9343506587688 + TRANS2_2 +
POPFIN, A = β + 2); r30 = 6 (TUP + hGRIND_even 9343506587688
+ TUP2_1 + TDN + TRANS2_1 + POPFIN, A = β + 4); and the
band 8 ≤ r30 ≤ 37374026350766 (TOP76_BAND, by CLEANG_even
at counter 8516349784690, A = r30 + β − 2).  Hence

**TAIL2_END30 is proved for 8516349784694 ≤ j ≤ 27203362960076**
(TOP29 parameters), via TAIL2_END30_of76 / ESC_ERA_LAW_76
(Grind44p.v) and Loop.v Part 4ak (ESC_ITER_BIG8_76).

At the thirty-first fence r30 ≥ 37374026350768 (j30 ≥
18687013175384; TOP29 parameter j ≥ 27203362960077) the walk
instead reaches the GRIND31 pair (r30 − 6, 2) at counter
8516349784690 and DIPGRIND (8516349784690,
r30 − 37374026350766) descends a thirty-first time onto the
DIP31 spine.  The new residual is TAIL2_END31 (Grind44p.v),
verbatim:

  forall j beta, 18687013175384 <= j -> 2 <= beta ->
  exists pb A, beta <= A /\
    hsteps (HB [1959700014303; 325047868718; 54625962029; 7334756709; 4984960966; 738785132; 53365157; 10530727; 5292201; 1451615; 783327; 268955; 145038; 12518; 1604; 185; 122; 20; 0] 11684714049078 1 18687013175381
              ((2*j, 2)::(1,1)::repeat (1,2) (beta-1)) 1)
           (HB pb A 1 (2*beta+1) [] 1).

So after Phase 76, H_LOOP's ESC side rests on **TAIL2_END31
alone**; the other residuals are unchanged (settled B2 ≥ 37
fenced; ESC-landing prefixes at iterations ≥ 3; the
blank-tape → R segment outside H_LOOP proper).

Phase 76 is a NON-carry phase: with ms = T76 mod 2^20 =
270376, 2·ms + 4 = 540756 = (SH30 − 1) mod 2^20 exactly, so
the plain E76a2 route applies in Grind44ab.v (NUM76a:
18687013175380 = 2·9343506587688 + 4); the Phase 71 carry fix
is present in the generator but not exercised (the generator
itself printed carry = False).  All big arithmetic again
goes through the Horner route; the S-identities are in atom
form from the start; the per-file hGRIND_even tokens
(@T75@ front / @T76@ closings) and the pre-compile pinning
sweep were applied as usual (front literals 4258174892343
pinned by S75g1/S75g2 in Grind43h.v, closings 9343506587688
by S76g1/S76g2 in Grind44h.v); the pre-compile md5 sweep
showed zero pre-existing canonical files overwritten
(additions only, plus the Loop.v patch).  Phase 76
incidents (none touches a proved statement): the beta = 3
chain's first launch failed on a shell &&/& precedence
mishap (it ran from the wrong working directory;
relaunched with absolute paths, the chain completed its
8,239 steps and verified); the adaptation of the compile
script initially named a nonexistent mirror reference
(compile75.sh, not compile76.sh) and was corrected and
re-run clean; the working-tree compile driver was killed
once by a service restart (at Grind44g73) and the rebuild
driver four times during the post-build watch (at 83,
2800, 3791 and 4518 files) -- the resumable skip-existing
drivers completed every time.
The canonical file set is now 4,523 files, 598,652 lines,
with 427 closed audits, no Admitted/Axiom/Parameter
anywhere; the full clean rebuild (rebuild76) reproduces
every .vo byte-identically (Std.vo after the standing
working-tree recompile).

## Phase 77 — the thirty-first descent: TAIL2_END31 modulo TAIL2_END32

Phase 77 discharges the Phase 76 residual.  The Python harness
`rocq/hsim77.py` (generated by the same RLE-classifier pipeline)
first re-verified the whole descent machinery at the new scale:
the RLE stepper reproduced the Phase 59–76 classified chains
exactly (138,310 steps in total, 0 mismatches), and the two
chains at the TOP30 entry (j, β) = (18687013175384, 2) and
(18687013175384, 3) run for 38 classified steps to the era
landing and are identical modulo the β tail over steps 1..36
(the front plus all 30 cascade steps), so the parse is
β-uniform.  The TOP31 finals were asserted verbatim at seven
points and walked primitively (Part 2, all PASS), and the
primitive-step audit of the machine rules passed (Part 4).  Two
honest deviations, both forced by scale and both the standing
practice since Phase 60: the band edge and the thirty-second
fence were walked at classify granularity only.  The
band-edge configuration carries the run SP(18687013175380)
(≈ 1.87 × 10¹³ pairs); materialising it as a tuple list for
the primitive walker OOM-kills in this cell, so the band walk
was performed by the (independently validated) classifier,
reproducing the label path sTUP, hGRIND_even 18687013175381,
TUP2_1, TDN, sTUP, CLEANG_even 37374026350765, TRANS2_1, pop12
onto A = 74748052701538 at the band edge j31 = 37374026350769,
and the same label path at the band-interior point
(1000000, 3) with CLEANG_even 999996.  The fence walk (the
GRIND32 state and the thirty-second DIPGRIND landing, at
j31 = 37374026350770 / 37374026350771 / 112122079052307) was
likewise performed at classify granularity; its third test
point 112122079052307 = 3 × 37374026350769 lies outside the
band by construction.  No span-sliced walk queues were built
this phase (the Phases 60–76 pattern): hsim77 Parts 1/1b/1c
were not executed, by design.

Characterisation of the thirty-first descent (all of it
machine-checked below).  From the TOP30 state, the front
(sTUP, hGRIND_even 9343506587688, TUP2_1, TDN, sTUP) reaches
GRIND31, the configuration HB [11684714049078; TOP30F]
18687013175380 3 2 W, and DIPGRIND (18687013175380, 2·j31)
descends onto the DIP31 spine at j31 = j − 18687013175383,
W = ((2·j31, 2), (1, 1)) + SP(β − 1).  From the spine the
walk follows a FIXED parse of **30 steps** — 7
sub-lemmas CASCADE77a–CASCADE77f in the generator's
segmentation, with label histogram (β = 2 chain) sTUP 6,
TDN 4, PX2A 3, pop12 3, PUSH 2, DIPGRIND 2 (minimum
r = 215795944658; no r = 1 step, so the Phase 69 merge-gap
branch goes unused), hGRIND_even 2, TUP2_1 2, CLEANG_even 2,
TRANS2_1 2, hGRIND 1, POP 1.  Like Phases 73/74/76 (and
unlike Phase 75), CASCADE77 contains NO interior DIPDESC
steps.  The last cascade step is a pop12 (18687013175382)
landing on the TOP31 state

  HB [3919400028609; 2175495958960; 116586680769; 59610922995; 738785132; 53365157; 10530727; 5292201; 1451615; 783327; 268955; 145038; 12518; 1604; 185; 122; 20; 0] 26452327195851 1 37374026350767 W,

whose frame SHRANK by one block against TOP30 (19 blocks
against 20 — after Phase 76's 23 → 20 shrink, the frame
shrinks again; the frame size is data, not a trend).
Writing S31 = 26452327195851, SH31 = 37374026350767 and
T77 = (SH31 − 5)/2 = 18687013175381 (the TOP31 closings'
hGRIND_even parameter, = SH30), the TOP31 closings by
r31 = 2·j31 are: r31 = 2 (TRANS2_1 + POPFIN, A = SH31 + β);
r31 = 4 (TUP + hGRIND_even 18687013175381 + TRANS2_2 +
POPFIN, A = β + 2); r31 = 6 (TUP + hGRIND_even 18687013175381
+ TUP2_1 + TDN + TRANS2_1 + POPFIN, A = β + 4); and the
band 8 ≤ r31 ≤ 74748052701538 (TOP77_BAND, by CLEANG_even
at counter 18687013175380, A = r31 + β − 2).  Hence

**TAIL2_END31 is proved for 18687013175384 ≤ j ≤ 56061039526152**
(TOP30 parameters), via TAIL2_END31_of77 / ESC_ERA_LAW_77
(Grind45p.v) and Loop.v Part 4al (ESC_ITER_BIG8_77).

At the thirty-second fence r31 ≥ 74748052701540 (j31 ≥
37374026350770; TOP30 parameter j ≥ 56061039526153) the walk
instead reaches the GRIND32 pair (r31 − 6, 2) at counter
18687013175380 and DIPGRIND (18687013175380,
r31 − 74748052701538) descends a thirty-second time onto the
DIP32 spine.  The new residual is TAIL2_END32 (Grind45p.v),
verbatim:

  forall j beta, 37374026350770 <= j -> 2 <= beta ->
  exists pb A, beta <= A /\
    hsteps (HB [3919400028609; 2175495958960; 116586680769; 59610922995; 738785132; 53365157; 10530727; 5292201; 1451615; 783327; 268955; 145038; 12518; 1604; 185; 122; 20; 0] 26452327195851 1 37374026350767
              ((2*j, 2)::(1,1)::repeat (1,2) (beta-1)) 1)
           (HB pb A 1 (2*beta+1) [] 1).

So after Phase 77, H_LOOP's ESC side rests on **TAIL2_END32
alone**; the other residuals are unchanged (settled B2 ≥ 37
fenced; ESC-landing prefixes at iterations ≥ 3; the
blank-tape → R segment outside H_LOOP proper).

Phase 77 is a CARRY phase (the first since Phase 71): with
ms = T77 mod 2^20 = 540757, 2·ms + 4 = 1081518 = 2^20 +
32942 overshoots the modulus, and mx = (SH31 − 1) mod 2^20
= 32942, so the plain route does not apply in Grind45ab.v
(NUM77a: 37374026350766 = 2·18687013175381 + 4); the
generator takes the Phase 71 carry branch via the small
identity E77a2: 17821324 + 17821324 + 1 = 35642649 (with
T77 = 1048576 × 17821324 + 540757), and printed carry = True
itself.  All big arithmetic again goes through the Horner
route; the S-identities are in atom form from the start; the
per-file hGRIND_even tokens (@T76@ front / @T77@ closings)
and the pre-compile pinning sweep were applied as usual
(front literals 9343506587688 pinned by S76g1/S76g2 in
Grind44h.v, closings 18687013175381 by S77g1/S77g2 in
Grind45h.v); the pre-compile md5 sweep showed zero
pre-existing canonical files overwritten (additions only,
plus the Loop.v patch).  Phase 77 incidents (none touches a
proved statement): the first finals77.py run failed with a
NameError (the harness adapter missed the bare-name pairs
for the F-definition lines; fixed directly in finals77.py
and re-run to a full PASS); the clean-rebuild driver was killed six times by service
restarts during the post-build watch (at 70, 763, 1725,
2725, 3787 and 4481 files) -- the resumable skip-existing
driver completed every time.
The canonical file set is now 4,599 files, 601,236 lines,
with 434 closed audits, no Admitted/Axiom/Parameter
anywhere; the full clean rebuild (rebuild77) reproduces
every .vo byte-identically (Std.vo after the standing
working-tree recompile).

## Phase 78 — the thirty-second descent: TAIL2_END32 modulo TAIL2_END33

Phase 78 discharges the Phase 77 residual.  The Python harness
`rocq/hsim78.py` (generated by the same RLE-classifier pipeline)
first re-verified the whole descent machinery at the new scale:
the RLE stepper reproduced the Phase 59–77 classified chains
exactly (138,386 steps in total, 0 mismatches), and the two
chains at the TOP31 entry (j, β) = (37374026350770, 2) and
(37374026350770, 3) run for 33,761 classified steps to the era
landing and are identical modulo the β tail over steps 1..33759
(the front plus all 33,753 cascade steps), so the parse is
β-uniform.  The TOP32 finals were asserted verbatim at seven
points and walked primitively (Part 2, all PASS), and the
primitive-step audit of the machine rules passed (Part 4).  Two
honest deviations, both forced by scale and both the standing
practice since Phase 60: the band edge and the thirty-third
fence were walked at classify granularity only.  The
band-edge configuration carries the run SP(37374026350766)
(≈ 3.74 × 10¹³ pairs); materialising it as a tuple list for
the primitive walker OOM-kills in this cell, so the band walk
was performed by the (independently validated) classifier,
reproducing the label path sTUP, hGRIND_even 38841989862859,
TUP2_1, TDN, sTUP, CLEANG_even 77683979725721, TRANS2_1, pop12
onto A = 155367959451450 at the band edge j32 = 77683979725725,
and the same label path at the band-interior point
(1000000, 3) with CLEANG_even 999996.  The fence walk (the
GRIND33 state and the thirty-third DIPGRIND landing, at
j32 = 77683979725726 / 77683979725727 / 233051939177175) was
likewise performed at classify granularity; its third test
point 233051939177175 = 3 × 77683979725725 lies outside the
band by construction.  No span-sliced walk queues were built
this phase (the Phases 60–77 pattern): hsim78 Parts 1/1b/1c
were not executed, by design.

Characterisation of the thirty-second descent (all of it
machine-checked below).  From the TOP31 state, the front
(sTUP, hGRIND_even 18687013175381, TUP2_1, TDN, sTUP) reaches
GRIND32, the configuration HB [26452327195851; TOP31F]
37374026350766 3 2 W, and DIPGRIND (37374026350766, 2·j32)
descends onto the DIP32 spine at j32 = j − 37374026350769,
W = ((2·j32, 2), (1, 1)) + SP(β − 1).  From the spine the
walk follows a FIXED parse of **33,753 steps** — 1,280
sub-lemmas in the generator's segmentation, with label
histogram (β = 2 chain) sTUP 7601, TDN 4891, pop12 4422,
DIPGRIND 3330 (minimum r = 2; no r = 1 step, so the Phase 69
merge-gap branch goes unused), TUP2_1 2651, hGRIND_even 2133,
PUSH 1900, PX2A 1455, POP 1239, TRANS2_1 861, PUSHX 767,
CLEANG_odd 604, CLEANG_even 601, PX2B0 430, PX2Bgen 429,
PX2A0 250, hGRIND 148, TRANS2_2 41.  CASCADE78 is the longest
cascade of the descent so far (Phase 75's 18,395 steps was
the previous record), and like Phases 73/74/76/77 it contains
NO interior DIPDESC steps.  The last cascade step is a pop12
(37374026350768) landing on the TOP32 state

  HB [10106216237377; 2233776158023; 1436775402621; 241220104986; 57312779671; 31696360192; 3093764430; 428538070; 103525467; 55903909; 14145339; 8464461; 1652227; 1008179; 138633; 87682; 15090; 2233; 1376; 163; 73; 48; 5] 53051626465216 1 77683979725723 W,

whose frame GREW by five blocks against TOP31 (24 blocks
against 19 — after Phase 77's 20 → 19 shrink, the frame
grows again; the frame size is data, not a trend).
Writing S32 = 53051626465216, SH32 = 77683979725723 and
T78 = (SH32 − 5)/2 = 38841989862859 (the TOP32 closings'
hGRIND_even parameter, = SH31), the TOP32 closings by
r32 = 2·j32 are: r32 = 2 (TRANS2_1 + POPFIN, A = SH32 + β);
r32 = 4 (TUP + hGRIND_even 38841989862859 + TRANS2_2 +
POPFIN, A = β + 2); r32 = 6 (TUP + hGRIND_even 38841989862859
+ TUP2_1 + TDN + TRANS2_1 + POPFIN, A = β + 4); and the
band 8 ≤ r32 ≤ 155367959451450 (TOP78_BAND, by CLEANG_even
at counter 37374026350766, A = r32 + β − 2).  Hence

**TAIL2_END32 is proved for 37374026350770 ≤ j ≤ 114957906076494**
(TOP31 parameters), via TAIL2_END32_of78 / ESC_ERA_LAW_78
(Grind46p.v) and Loop.v Part 4am (ESC_ITER_BIG8_78).

At the thirty-third fence r32 ≥ 155367959451452 (j32 ≥
77683979725726; TOP31 parameter j ≥ 114957906076495) the walk
instead reaches the GRIND33 pair (r32 − 6, 2) at counter
37374026350766 and DIPGRIND (37374026350766,
r32 − 155367959451450) descends a thirty-third time onto the
DIP33 spine.  The new residual is TAIL2_END33 (Grind46p.v),
verbatim:

  forall j beta, 77683979725726 <= j -> 2 <= beta ->
  exists pb A, beta <= A /\
    hsteps (HB [10106216237377; 2233776158023; 1436775402621; 241220104986; 57312779671; 31696360192; 3093764430; 428538070; 103525467; 55903909; 14145339; 8464461; 1652227; 1008179; 138633; 87682; 15090; 2233; 1376; 163; 73; 48; 5] 53051626465216 1 77683979725723
              ((2*j, 2)::(1,1)::repeat (1,2) (beta-1)) 1)
           (HB pb A 1 (2*beta+1) [] 1).

So after Phase 78, H_LOOP's ESC side rests on **TAIL2_END33
alone**; the other residuals are unchanged (settled B2 ≥ 37
fenced; ESC-landing prefixes at iterations ≥ 3; the
blank-tape → R segment outside H_LOOP proper).

Phase 78 is NOT a carry phase (unlike Phase 77): with
ms = T78 mod 2^20 = 136651, 2·ms + 4 = 273306 equals
mx = (SH32 − 1) mod 2^20 exactly, so the plain route applies
in Grind46ab.v (NUM78a: 77683979725722 = 2·38841989862859 + 4);
the generator printed carry = False itself.  All big
arithmetic again goes through the Horner route; the
S-identities are in atom form from the start; the per-file
hGRIND_even tokens (@T77@ front / @T78@ closings) and the
pre-compile pinning sweep were applied as usual (front
literals 18687013175381 pinned by S77g1/S77g2 in Grind45h.v,
closings 38841989862859 by S78g1/S78g2 in Grind46h.v); the
pre-compile md5 sweep showed zero pre-existing canonical
files overwritten (additions only, plus the Loop.v patch).
The cascade's size forced one generator extension: at 1,280
segments the two-letter segment names (a..zz, 702 names) ran
out, so the generator's naming continues with three letters
past 'zz' (the splitter's (length, name) sort preserves the
order; no proved statement is affected).  Phase 78 incidents
(none touches a proved statement): the first two finals78.py
runs failed with NameErrors (the harness adapter missed the
bare-name pairs for the F-definition lines, then for the
expected-A table; fixed directly in finals78.py and re-run
to a full PASS); the first gen78.py run died in the segment
namer described above (fixed by the three-letter extension
and re-run); the working-tree compile stopped once at Grind46ab.v, whose eqb/vm_compute quotient-doubling E78a2 (37042608 + 37042608 = 74085216) materialises ~74M unary constructors and OOM-kills in this cell (bisected with scratch files; E78a/E78a2 now use the cbn/nia route, and the tail generator was patched to emit exactly that); the working-tree compile driver was killed three times by service restarts and the clean-rebuild driver eight times (at 74, 909, 1705, 2816, 3816, 4520, 6201 and 6511 files) -- the resumable skip-existing drivers completed every time.
The canonical file set is now 6,729 files, 866,708 lines,
with 441 closed audits, no Admitted/Axiom/Parameter
anywhere; the full clean rebuild (rebuild78) reproduces
every .vo byte-identically (Std.vo after the standing
working-tree recompile).

## Phase 79 — the thirty-third descent: TAIL2_END33 modulo TAIL2_END34

Phase 79 discharges the Phase 78 residual.  The Python harness
`rocq/hsim79.py` (generated by the same RLE-classifier pipeline)
first re-verified the whole descent machinery at the new scale:
the RLE stepper reproduced the Phase 59–78 classified chains
exactly (205,908 steps in total, 0 mismatches), and the two
chains at the TOP32 entry (j, β) = (77683979725726, 2) and
(77683979725726, 3) run for 25 classified steps to the era
landing and are identical modulo the β tail over steps 1..23
(the front plus all 17 cascade steps), so the parse is
β-uniform.  The TOP33 finals were asserted verbatim at seven
points and walked primitively (Part 2, all PASS), and the
primitive-step audit of the machine rules passed (Part 4).  Two
honest deviations, both forced by scale and both the standing
practice since Phase 60: the band edge and the thirty-fourth
fence were walked at classify granularity only.  The
band-edge configuration carries the run SP(77683979725722)
(≈ 1.55 × 10¹⁴ pairs); materialising it as a tuple list for
the primitive walker OOM-kills in this cell, so the band walk
was performed by the (independently validated) classifier,
reproducing the label path sTUP, hGRIND_even 77683979725723,
TUP2_1, TDN, sTUP, CLEANG_even 155367959451449, TRANS2_1, pop12
onto A = 310735918902906 at the band edge j33 = 155367959451453,
and the same label path at the band-interior point
(1000000, 3) with CLEANG_even 999996.  The fence walk (the
GRIND34 state and the thirty-fourth DIPGRIND landing, at
j33 = 155367959451454 / 155367959451455 / 466103878354359) was
likewise performed at classify granularity; its third test
point 466103878354359 = 3 × 155367959451453 lies outside the
band by construction.  No span-sliced walk queues were built
this phase (the Phases 60–78 pattern): hsim79 Parts 1/1b/1c
were not executed, by design.

Characterisation of the thirty-third descent (all of it
machine-checked below).  From the TOP32 state, the front
(sTUP, hGRIND_even 38841989862859, TUP2_1, TDN, sTUP) reaches
GRIND33, the configuration HB [53051626465216; TOP32F]
77683979725722 3 2 W, and DIPGRIND (77683979725722, 2·j33)
descends onto the DIP33 spine at j33 = j − 77683979725725,
W = ((2·j33, 2), (1, 1)) + SP(β − 1).  From the spine the
walk follows a FIXED parse of **17 steps** — 4 sub-lemmas in
the generator's segmentation, with label histogram (β = 2
chain) sTUP 3, TDN 2, PX2A 2, pop12 2, PUSH 1, DIPGRIND 1
(r = 32839193990460; no r = 1 step, so the Phase 69
merge-gap branch goes unused), hGRIND 1, POP 1,
hGRIND_even 1, TUP2_1 1, CLEANG_even 1, TRANS2_1 1.
CASCADE79 is the shortest cascade since Phase 73's 17 steps
(Phase 77's 30 was the previous short mark; Phase 78's
33,753 the longest — the cascade length is data, not a
trend), and like Phases 73/74/76/77/78 it contains NO
interior DIPDESC steps.  The last cascade step is a pop12
(77683979725724) landing on the TOP33 state

  HB [22446208632779; 11542991639998; 241220104986; 57312779671; 31696360192; 3093764430; 428538070; 103525467; 55903909; 14145339; 8464461; 1652227; 1008179; 138633; 87682; 15090; 2233; 1376; 163; 73; 48; 5] 110523173716183 1 155367959451451 W,

whose frame SHRANK by one block against TOP32 (23 blocks
against 24 — after Phase 78's 19 → 24 growth, the frame
shrinks again; the frame size is data, not a trend).
Writing S33 = 110523173716183, SH33 = 155367959451451 and
T79 = (SH33 − 5)/2 = 77683979725723 (the TOP33 closings'
hGRIND_even parameter, = SH32), the TOP33 closings by
r33 = 2·j33 are: r33 = 2 (TRANS2_1 + POPFIN, A = SH33 + β);
r33 = 4 (TUP + hGRIND_even 77683979725723 + TRANS2_2 +
POPFIN, A = β + 2); r33 = 6 (TUP + hGRIND_even 77683979725723
+ TUP2_1 + TDN + TRANS2_1 + POPFIN, A = β + 4); and the
band 8 ≤ r33 ≤ 310735918902902 (TOP79_BAND, by CLEANG_even
at counter 77683979725722, A = r33 + β − 2).  Hence

**TAIL2_END33 is proved for 77683979725726 ≤ j ≤ 233051939177178**
(TOP32 parameters), via TAIL2_END33_of79 / ESC_ERA_LAW_79
(Grind47p.v) and Loop.v Part 4an (ESC_ITER_BIG8_79).

At the thirty-fourth fence r33 ≥ 310735918902904 (j33 ≥
155367959451454; TOP32 parameter j ≥ 233051939177179) the walk
instead reaches the GRIND34 pair (r33 − 6, 2) at counter
77683979725722 and DIPGRIND (77683979725722,
r33 − 310735918902902) descends a thirty-fourth time onto the
DIP34 spine.  The new residual is TAIL2_END34 (Grind47p.v),
verbatim:

  forall j beta, 155367959451454 <= j -> 2 <= beta ->
  exists pb A, beta <= A /\
    hsteps (HB [22446208632779; 11542991639998; 241220104986; 57312779671; 31696360192; 3093764430; 428538070; 103525467; 55903909; 14145339; 8464461; 1652227; 1008179; 138633; 87682; 15090; 2233; 1376; 163; 73; 48; 5] 110523173716183 1 155367959451451
              ((2*j, 2)::(1,1)::repeat (1,2) (beta-1)) 1)
           (HB pb A 1 (2*beta+1) [] 1).

So after Phase 79, H_LOOP's ESC side rests on **TAIL2_END34
alone**; the other residuals are unchanged (settled B2 ≥ 37
fenced; ESC-landing prefixes at iterations ≥ 3; the
blank-tape → R segment outside H_LOOP proper).

Phase 79 is NOT a carry phase (like Phase 78, unlike
Phase 77): with ms = T79 mod 2^20 = 273307, 2·ms + 4 = 546618
equals mx = (SH33 − 1) mod 2^20 exactly, so the plain route
applies in Grind47ab.v (NUM79a: 155367959451450 =
2·77683979725723 + 4); the generator printed carry = False
itself.  All big arithmetic again goes through the Horner
route; the S-identities are in atom form from the start; the
per-file hGRIND_even tokens (@T78@ front / @T79@ closings) and
the pre-compile pinning sweep were applied as usual (front
literals 38841989862859 pinned by S78g1/S78g2 in Grind46h.v,
closings 77683979725723 by S79g1/S79g2 in Grind47h.v); the
pre-compile md5 sweep showed zero pre-existing canonical
files overwritten (54 additions only, plus the Loop.v
patch).  Phase 79 incidents (none touches a proved
statement): the working-tree compile driver was killed once
by a service restart while Grind47p.v was compiling (2 of
the file's 3 audits had closed; the skip-existing
driver was relaunched and Grind47p.v then compiled in full,
~15 minutes — the p-file's cost at this scale); the clean
rebuild driver was stopped twice by OOM kills on borderline
legacy files (Grind25 at peak 5,772 MiB and Grind28ak at
5,767 MiB; both passed on retry — rebuild78's peaks for the
same files were 5,493 and 4,789 MiB, so this is GC variance
at the cell's memory edge, not a regression) and killed
seven times by service restarts (at 582, 1516, 3552, 4326,
6066, 6380 and 6684 files) — the resumable skip-existing
driver completed on its tenth run.  The canonical file set
is now 6,783 files, 868,893 lines, with 448 closed audits,
no Admitted/Axiom/Parameter anywhere; the full clean
rebuild (rebuild79) reproduces every .vo byte-identically
(Std.vo after the standing working-tree recompile).


## Toolchain

- **Coq 8.18.0** (the proof assistant, pre-Rocq rename; compiled with OCaml
  4.14.1). No system-wide install: the distribution packages were fetched
  with a workspace-local apt state and extracted under
  `~/workspace/coq-toolchain/`; the wrapper `rocq/coqcw` (with `rocq/env.sh`)
  sets `COQLIB`, `OCAMLFIND_CONF`, etc. and invokes that `coqc`.
- Build (from `~/workspace/busy-beaver/rocq/`), in dependency order:

  ```
  ./coqcw TM.v        # machine, execution, entry lemmas, M1–M4
  ./coqcw Configs.v   # concrete configurations (generated)
  ./coqcw Finite.v    # finite segments by kernel computation
  ./coqcw Sections.v  # standard frame: five rules + REGEN
  ./coqcw Mirror.v    # right-edge entry + mirror rules + RI
  ./coqcw TokenPass.v # token pass: Cycle Lemma Gamma + the exit
  ./coqcw DiagPass.v  # #16 stage 2: the diagonal token pass (Phase 30)
  ./coqcw Recoord.v   # #16: re-coordinatisation stages 1-3
  ./coqcw Era.v       # #18: ENTRY_gen, Grind Lemma G', ERA_LAW
  ./coqcw EraGen.v    # #18: ERA_GEN, the general-residue era law (Phase 35)
  ./coqcw Esc.v       # #19 pieces: POP2, probe prefix E1-E5
  ./coqcw Dev.v       # #19: deviation step lists (Phase 28)
  ./coqcw Grind.v     # #19: frame-general lists, word model, G'' pieces
  ./coqcw Grind2.v    # #19: G'' endpoint + ESC-era law (Phase 29)
  ./coqcw EraEven.v   # #18: the even-residue era law (Phase 39; requires Grind/Grind2)
  ./coqcw Grind3.v    # #19: REBASE + ESC-era law to R <= 40 (Phase 31)
  ./coqcw Grind4.v    # #19: second re-basing, ESC-era law to R <= 114 (Phase 33)
  ./coqcw Grind5.v    # #19: third re-basing dip bottoms, hGRIND_dev0 (Phase 36)
  ./coqcw Grind6.v    # #19: merged unwind, ESC-era law to R <= 268 (Phase 37)
  ./coqcw Grind7.v    # #19: phase-6 merged unwind, ESC-era law to R <= 602 (Phase 38)
  ./coqcw Grind8.v    # #19: phase-7 merged unwind, ESC-era law to R <= 1276 (Phase 40)
  ./coqcw Grind9.v    # #19: phase-8 entry + stages A-C, DIPDESC_even, fenced cascade (Phase 41)
  ./coqcw Grind10.v   # #19: cascade landing: CASCADE_STAGE4/POPFIN + reduction to CASCADE_LANDING (Phase 42)
  ./coqcw Grind11.v   # #19: cascade stages 1-3 in the era regime + reduction to CASCADE_STAGE4_BIG (Phase 43)
  ./coqcw Grind12.v   # #19: stage-4 boundary grind segments (GG_boundary) + reduction to CASCADE_STAGE4_TAIL (Phase 44)
  ./coqcw Grind13.v   # #19: the stage-4 tail at the era slice (TAIL_LAYER0/1, TAIL2_CLEAN) + reduction to TAIL2_BIG (Phase 45)
  ./coqcw Grind14.v   # #19: the TAIL2_BIG descent (DIPGRIND, DESCENT46, END46) + reduction to TAIL2_END (Phase 46)
  ./coqcw Grind15.v   # #19: the END re-descent (CASCADE47, TOP47) + TAIL2_END for 3714 <= k <= 11142, reduction to TAIL2_END2 (Phase 47)
  ./coqcw Grind16.v   # #19: the TOP second descent (CASCADE48, TOP48) + TAIL2_END2 for 7430 <= j <= 23730, reduction to TAIL2_END3 (Phase 48)
  ./coqcw Grind17.v   # #19: the TOP2 third descent (CASCADE49, TOP49) + TAIL2_END3 for 16302 <= j <= 48906, reduction to TAIL2_END4 (Phase 49)
  ./coqcw Grind18.v   # #19: the TOP3 fourth descent (CASCADE50, TOP50) + TAIL2_END4 for 32606 <= j <= 99728, reduction to TAIL2_END5 (Phase 50)
  ./coqcw Grind19.v   # #19: the TOP4 fifth descent (CASCADE51, TOP51) + TAIL2_END5 for 67124 <= j <= 201372, reduction to TAIL2_END6 (Phase 51)
  ./coqcw Grind20.v   # #19: the TOP5 sixth descent (CASCADE52, TOP52) + TAIL2_END6 for 134250 <= j <= 457538, reduction to TAIL2_END7 (Phase 52)
  ./coqcw Grind21.v   # #19: the TOP6 seventh descent (CASCADE53, TOP53) + TAIL2_END7 for 323290 <= j <= 969870, reduction to TAIL2_END8 (Phase 53)
  ./coqcw Grind22.v   # #19: the TOP7 eighth descent (CASCADE54, TOP54) + TAIL2_END8 for 646582 <= j <= 2072506, reduction to TAIL2_END9 (Phase 54)
  ./coqcw Grind23.v   # #19: the TOP8 ninth descent (CASCADE55, TOP55) + TAIL2_END9 for 1425926 <= j <= 4277778, reduction to TAIL2_END10 (Phase 55)
  ./coqcw Grind24.v   # #19: the TOP9 tenth descent (CASCADE56, TOP56) + TAIL2_END10 for 2851854 <= j <= 8789330, reduction to TAIL2_END11 (Phase 56)
  ./coqcw Grind25.v   # #19: the TOP10 eleventh descent (CASCADE57, TOP57) + TAIL2_END11 for 5937478 <= j <= 17812434, reduction to TAIL2_END12 (Phase 57)
  ./coqcw Grind26.v   # #19: the TOP11 twelfth descent part 1 (CASCADE58a-g, NUM58/REP58) (Phase 58)
  ./coqcw Grind26a.v  # #19: Phase 58 factored closed identities (S58r/f/g, VM-proved) (Phase 58)
  ./coqcw Grind26b.v  # #19: the TOP11 twelfth descent part 2 (CASCADE58h-r, CASCADE58) (Phase 58)
  ./coqcw Grind26c.v  # #19: TOP58_TO_TOP12, the TOP11 front onto TOP12 (Phase 58)
  ./coqcw Grind26d.v  # #19: TOP58_2, the r12' = 2 closing (Phase 58)
  ./coqcw Grind26e.v  # #19: TOP58_4, the r12' = 4 closing (Phase 58)
  ./coqcw Grind26f.v  # #19: TOP58_6, the r12' = 6 closing (Phase 58)
  ./coqcw Grind26g.v  # #19: TOP58_BAND + TAIL2_END12 for 11874958 <= j <= 41278052, reduction to TAIL2_END13 (Phase 58)
  ./coqcw Grind27a.v  # #19: Phase 59 factored closed facts I (S59f1-f3, S59g0, S59a1, VM-proved) (Phase 59)
  ./coqcw Grind27h.v  # #19: Phase 59 factored closed facts II (S59g1/g2, S59h0, NUM59b, NUM59e, VM-proved) (Phase 59)
  ./coqcw Grind27i.v  # #19: Phase 59 factored closed facts III (S59rs1-3, S59ru1, VM-proved) (Phase 59)
  ./coqcw Grind27j.v  # #19: NUM59a, the 58.8M add/mul identity by the split + ring-reshape proof (Phase 59)
  ./coqcw Grind27k.v  # #19: Phase 59 factored closed facts IV (NUM59f, NUM59g) (Phase 59)
  ./coqcw Grind27l.v  # #19: Phase 59 factored closed facts V (NUM59h, NUM59i) (Phase 59)
  ./coqcw Grind27m.v  # #19: Phase 59 factored closed facts VI (NUM59j, NUM59k) (Phase 59)
  ./coqcw Grind27n.v  # #19: Phase 59 factored closed facts VII (NUM59m, NUM59n) (Phase 59)
  ./coqcw Grind27o.v  # #19: Phase 59 factored closed facts VIII (S59ru2 by the split + ring-reshape proof, S59ru3) (Phase 59)
  ./coqcw Grind27.v   # #19: the TOP12 thirteenth descent part 1 (CASCADE59a-j, NUM59X/REP59) (Phase 59)
  ./coqcw Grind27b.v  # #19: the TOP12 thirteenth descent part 2 (CASCADE59k-u, CASCADE59) (Phase 59)
  ./coqcw Grind27c.v  # #19: TOP59_TO_TOP13, the TOP12 front onto TOP13 (Phase 59)
  ./coqcw Grind27d.v  # #19: TOP59_2, the r13' = 2 closing (Phase 59)
  ./coqcw Grind27e.v  # #19: TOP59_4, the r13' = 4 closing (Phase 59)
  ./coqcw Grind27f.v  # #19: TOP59_6, the r13' = 6 closing (Phase 59)
  ./coqcw Grind27g.v  # #19: TOP59_BAND + TAIL2_END13 for 29403096 <= j <= 88209288, reduction to TAIL2_END14 (Phase 59)
  ./coqcw Grind28a.v  # #19: Phase 60 factored closed facts I (S60f1-f4, S60a1, VM-proved) (Phase 60)
  ./coqcw Grind28b.v  # #19: Phase 60 factored closed facts II (S60g1, S60g2, VM-proved) (Phase 60)
  ./coqcw Grind28ae.v # #19: Phase 60 factored closed facts III (S60h0, VM-proved) (Phase 60)
  ./coqcw Grind28af.v # #19: NUM60b, the successor identity 74737818 = S 74737817 by eqb (Phase 60)
  ./coqcw Grind28ad.v # #19: NUM60g, the successor identity 74737819 = S 74737818 by eqb (Phase 60)
  ./coqcw Grind28q.v  # #19: NUM60e', the (V-1)-form identity 135985237 = S (135985237 - 1) (Phase 60)
  ./coqcw Grind28r.v  # #19: NUM60i', the (V-1)-form identity 135985236 = S (135985236 - 1) (Phase 60)
  ./coqcw Grind28s.v  # #19: NUM60n I, the div/mod halves for 135985238 = S 135985237 (Phase 60)
  ./coqcw Grind28w.v  # #19: NUM60n, the successor identity at 136M by div/mod decomposition (Phase 60)
  ./coqcw Grind28t.v  # #19: NUM60m1 I, the div/mod halves for 135985239 = S 135985238 (Phase 60)
  ./coqcw Grind28x.v  # #19: NUM60m1, the successor identity at 136M by div/mod decomposition (Phase 60)
  ./coqcw Grind28u.v  # #19: NUM60m I, the div/mod halves for 135985240 = S 135985239 (Phase 60)
  ./coqcw Grind28y.v  # #19: NUM60m, the successor identity at 136M by div/mod decomposition (Phase 60)
  ./coqcw Grind28f.v  # #19: NUM60h I, the div/mod halves for 135985236 = 135985237 - 1 (Phase 60)
  ./coqcw Grind28h.v  # #19: NUM60h, the predecessor identity at 136M by div/mod decomposition (Phase 60)
  ./coqcw Grind28g.v  # #19: NUM60k I, the div/mod halves for 135985236 = 135985239 - 3 (Phase 60)
  ./coqcw Grind28z.v  # #19: NUM60k, the fence identity at 136M by div/mod decomposition (Phase 60)
  ./coqcw Grind28e.v  # #19: NUM60f' I, the div/mod halves for 135985238 = S (S (135985237 - 1)) (Phase 60)
  ./coqcw Grind28k.v  # #19: NUM60f', the double-successor (V-1)-form identity by div/mod decomposition (Phase 60)
  ./coqcw Grind28v.v  # #19: NUM60j' I, the div/mod halves for 135985237 = S (S (135985236 - 1)) (Phase 60)
  ./coqcw Grind28aa.v # #19: NUM60j', the double-successor (V-1)-form identity by div/mod decomposition (Phase 60)
  ./coqcw Grind28d.v  # #19: NUM60a I, the div/mod halves for 135985236 = 2 * 67992616 + 4 (Phase 60)
  ./coqcw Grind28ab.v # #19: NUM60a, the grind identity at 136M by div/mod decomposition + symbolic sum decomposition (Phase 60)
  ./coqcw Grind28i.v  # #19: S60rv2 I / S60rv3, the div/mod halves for 135985237 = 18372853 + 2 * 58806192 (Phase 60)
  ./coqcw Grind28ac.v # #19: S60rv2, the final-pop split at 136M by div/mod decomposition + symbolic sum decomposition (Phase 60)
  ./coqcw Grind28c.v  # #19: Phase 60 frame-split identities (S60rr1-3, S60rt1-3, S60rv1, plain-proved) (Phase 60)
  ./coqcw Grind28am.v # #19: P660, the CLEANG_odd premise of CASCADE60 step 660 by the VM-cast leb route (Phase 60)
  ./coqcw Grind28ag.v # #19: the CASCADE60 prelude (NUM60X1-X66, REP60) (Phase 60)
  ./coqcw Grind28.v   # #19: the TOP13 fourteenth descent part 1 (CASCADE60a-e) (Phase 60)
  ./coqcw Grind28ah.v # #19: the TOP13 fourteenth descent part 2 (CASCADE60f-j) (Phase 60)
  ./coqcw Grind28j.v  # #19: the TOP13 fourteenth descent part 3 (CASCADE60k-q) (Phase 60)
  ./coqcw Grind28ai.v # #19: the TOP13 fourteenth descent part 4 (CASCADE60r) (Phase 60)
  ./coqcw Grind28ak.v # #19: the TOP13 fourteenth descent part 5 (CASCADE60s1) (Phase 60)
  ./coqcw Grind28al.v # #19: the TOP13 fourteenth descent part 6 (CASCADE60s2) (Phase 60)
  ./coqcw Grind28aj.v # #19: the TOP13 fourteenth descent part 7 (CASCADE60t-v, CASCADE60) (Phase 60)
  ./coqcw Grind28l.v  # #19: TOP60_TO_TOP14, the TOP13 front onto TOP14 (Phase 60)
  ./coqcw Grind28m.v  # #19: TOP60_2, the r14' = 2 closing (Phase 60)
  ./coqcw Grind28n.v  # #19: TOP60_4, the r14' = 4 closing (Phase 60)
  ./coqcw Grind28o.v  # #19: TOP60_6, the r14' = 6 closing (Phase 60)
  ./coqcw Grind28p.v  # #19: TOP60_BAND + TAIL2_END14 for 58806194 <= j <= 194791432, reduction to TAIL2_END15 (Phase 60)
  ./coqcw Loop.v      # cross-era loop assembly (Phase 32; ESC_ITER_114 Phase 33; ESC_ITER_268 Phase 37; ESC_ITER_602 Phase 38; ESC_ITER_1276 Phase 40; ESC_ITER_BIG8 Phase 42; ESC_ITER_BIG8_43 Phase 43; ESC_ITER_BIG8_44 Phase 44; ESC_ITER_BIG8_45 Phase 45; ESC_ITER_BIG8_46 Phase 46; ESC_ITER_BIG8_47 Phase 47; ESC_ITER_BIG8_48 Phase 48; ESC_ITER_BIG8_49 Phase 49; ESC_ITER_BIG8_50 Phase 50; ESC_ITER_BIG8_51 Phase 51; ESC_ITER_BIG8_52 Phase 52; ESC_ITER_BIG8_53 Phase 53; ESC_ITER_BIG8_54 Phase 54; ESC_ITER_BIG8_55 Phase 55; ESC_ITER_BIG8_56 Phase 56; ESC_ITER_BIG8_57 Phase 57; ESC_ITER_BIG8_58 Phase 58; ESC_ITER_BIG8_59 Phase 59; ESC_ITER_BIG8_60 Phase 60)
  ./coqcw Std.v       # standard-regime assembly: H_STD discharged (Phase 34)
  ```

  Clean rebuild from scratch (Phase 38): all twenty-one files compile with
  **no errors** in ~98 s (a few benign warnings: unused introduction
  patterns in `halt_iff`, a comment-delimiter warning, large-nat-literal
  notices in Finite.v). Every headline lemma below was checked with
  `Print Assumptions`: **“Closed under the global context”** — no axioms,
  no admits, anywhere. (Phase 39: the same clean rebuild over all
  twenty-two files, EraEven.v included, passes in ~2.5 min; Loop.v's
  audit list is now 21 lemmas, all closed.) (Phase 40: the same
  clean rebuild over all twenty-three files, Grind8.v included,
  passes in ~2 min; Loop.v's audit list is now 23 lemmas, all
  closed; Grind8.v's own audits — ESC_ERA_LAW_1276, GRIND108_MID,
  PHASE7_TO_MID — are closed.) (Phase 41: the same clean rebuild
  over all twenty-four files, Grind9.v included, passes in ~2 min;
  Grind9.v's own audits — DIPDESC_even, PHASE8_TO_MID,
  PHASE8_STAGE_A, PHASE8_STAGE_B, PHASE8_STAGE_C,
  PHASE8_TO_STAGE_D — and Dev.v's PX2Bgen audit are closed;
  Loop.v's audit list is unchanged at 23 lemmas, all closed.)
  (Phase 42: the same clean rebuild over all twenty-five
  files, Grind10.v included, passes; Grind10.v's own audits —
  CASCADE_STAGE4, CASCADE_POPFIN, ESC_TO_REGEN_BIG8_of,
  ESC_ERA_LAW_42 — and Loop.v's new ESC_ITER_BIG8 /
  ESC_ITER_BIG8_step audits are closed; a consolidated audit
  of 25 headline lemmas across all phases is closed.)
  (Phase 43: the same clean rebuild over all twenty-six
  files, Grind11.v included, passes in ~2.5 min; Grind11.v's
  own audits — pop12, GG_rounds_odd, GG_odd, CASCADE_STAGE1,
  CASCADE_STAGE23, CASCADE_STAGE23_r2_4,
  CASCADE_STAGE23_r2_2, CASCADE_LANDING_of, ESC_ERA_LAW_43 —
  and Loop.v's new ESC_ITER_BIG8_43 / ESC_ITER_BIG8_43_step
  audits are closed; a consolidated audit of 28 headline
  lemmas across all phases is closed.)
  (Phase 44: the same clean rebuild over all twenty-seven
  files, Grind12.v included, passes in ~2.6 min; Grind12.v's
  own audits — GG_rounds_part, GG_boundary, STAGE4_SEG1,
  STAGE4_SEG2, STAGE4_T1, STAGE4_T2, STAGE4_T3, STAGE4_T4,
  CASCADE_STAGE4_BIG_of, ESC_ERA_LAW_44 — and Loop.v's new
  ESC_ITER_BIG8_44 / ESC_ITER_BIG8_44_step audits are
  closed; a consolidated audit of 28 headline lemmas across
  all phases (the 12 new Phase 44 lemmas among them) is
  closed.)
  (Phase 45: the same clean rebuild over all twenty-eight
  files, Grind13.v included, passes in ~3.1 min; Grind13.v's
  own audits — TAIL_LAYER0, TAIL_LAYER1, TAIL2_CLEAN,
  TAIL2_ALL, TAIL_ERA_of, CASCADE_STAGE4_BIG_45,
  ESC_ERA_LAW_45 — and Loop.v's new ESC_ITER_BIG8_45 /
  ESC_ITER_BIG8_45_step audits are closed; a consolidated
  audit of 15 headline lemmas is closed.)
  (Phase 46: the same clean rebuild over all twenty-nine
  files, Grind14.v included, passes in ~3.5 min; Grind14.v's
  own audits — DIPGRIND, CLEANG_odd, CLEANG_even,
  TAIL2_FRONT, DESCENT46, END46_1, END46_2, END46_3,
  END46_big, TAIL2_BIG_of, ESC_ERA_LAW_46 — and Loop.v's
  new ESC_ITER_BIG8_46 / ESC_ITER_BIG8_46_step audits are
  closed; a consolidated audit of 21 headline lemmas is
  closed.)
  (Phase 47: the same clean rebuild over all thirty
  files, Grind15.v included, passes; Grind15.v's own
  audits — END47_FRONT, CASCADE47, END47_TO_TOP,
  TOP47_2, TOP47_4, TOP47_6, TOP47_BAND,
  TAIL2_END_of47, ESC_ERA_LAW_47 — and Loop.v's new
  ESC_ITER_BIG8_47 / ESC_ITER_BIG8_47_step audits are
  closed.)
  (Phase 48: the same clean rebuild over all
  thirty-one files, Grind16.v included, passes in
  ~6 min; Grind16.v's own audits — CASCADE48,
  TOP48_TO_TOP2, TOP48_2, TOP48_4, TOP48_6,
  TOP48_BAND, TAIL2_END2_of48, ESC_ERA_LAW_48 — and
  Loop.v's new ESC_ITER_BIG8_48 / ESC_ITER_BIG8_48_step
  audits are closed; Loop.v's audit list is now 37
  lemmas, all closed; 195 closed audits across all
  thirty-one build logs.)
  (Phase 49: the same clean rebuild over all
  thirty-two files, Grind17.v included, passes in
  ~7.5 min; Grind17.v's own audits — CASCADE49,
  TOP49_TO_TOP3, TOP49_2, TOP49_4, TOP49_6,
  TOP49_BAND, TAIL2_END3_of49, ESC_ERA_LAW_49 — and
  Loop.v's new ESC_ITER_BIG8_49 / ESC_ITER_BIG8_49_step
  audits are closed; Loop.v's audit list is now 39
  lemmas, all closed; 205 closed audits across all
  thirty-two build logs.)
  (Phase 50: the same clean rebuild over all
  thirty-three files, Grind18.v included, passes in
  ~9 min; Grind18.v's own audits — CASCADE50,
  TOP50_TO_TOP4, TOP50_2, TOP50_4, TOP50_6,
  TOP50_BAND, TAIL2_END4_of50, ESC_ERA_LAW_50 — and
  Loop.v's new ESC_ITER_BIG8_50 / ESC_ITER_BIG8_50_step
  audits are closed; Loop.v's audit list is now 41
  lemmas, all closed; 215 closed audits across all
  thirty-three build logs.)
  (Phase 51: the same clean rebuild over all
  thirty-four files, Grind19.v included, passes in
  ~10 min; Grind19.v's own audits — CASCADE51,
  TOP51_TO_TOP5, TOP51_2, TOP51_4, TOP51_6,
  TOP51_BAND, TAIL2_END5_of51, ESC_ERA_LAW_51 — and
  Loop.v's new ESC_ITER_BIG8_51 / ESC_ITER_BIG8_51_step
  audits are closed; Loop.v's audit list is now 43
  lemmas, all closed; 225 closed audits across all
  thirty-four build logs.)
  (Phase 52: the same clean rebuild over all
  thirty-five files, Grind20.v included, passes in
  ~11 min; Grind20.v's own audits — CASCADE52,
  TOP52_TO_TOP6, TOP52_2, TOP52_4, TOP52_6,
  TOP52_BAND, TAIL2_END6_of52, ESC_ERA_LAW_52 — and
  Loop.v's new ESC_ITER_BIG8_52 / ESC_ITER_BIG8_52_step
  audits are closed; Loop.v's audit list is now 45
  lemmas, all closed; 235 closed audits across all
  thirty-five build logs.)
- Representation: list-zipper configurations `(state, left, right)`,
  head on `hd right`, blanks implicit — the list-based style of the
  bbchallenge Coq developments (Coq-BB5), specialised to this machine.
  `run n c = Some c'` is the fuel-based executor; a `Some` result already
  certifies that no step on the way halted (cf. `halt_iff`).

## What is proved in Rocq

### TM.v — framework and the halt criterion (component #8, complete)

- `trans`, `step`, `run`, `cfg_blank`, `tape_of`; `run_split`,
  `run_some_step_neq`, `halt_iff` (a step fails ⟺ E-on-0 read — the only
  undefined transition).
- Entry (predecessor) lemmas `pred_E/D/C/F/B` by finite inspection of the
  table: E only from D-on-1; D only from C-on-0; C only from B-on-0 or
  F-on-0; F only from D-on-0, E-on-1 or F-on-1; B only from A-on-0 or B-on-1,
  each with the exact successor shape.
- **M1** (`M1_fwd`, `M1_rev`): halting ⟺ a C-on-0 read whose left cells are
  (1, 0) (zipper form of tape[p−1] = 1, tape[p−2] = 0).
- **M2**: B-entry into that C is always safe. **M3**: the D-on-0 route into
  F is safe (C reads the 1 that D wrote). Both as stated in
  `post-R-proof.md` §1.
- **M4** (`danger`, `M4_rev_local`, `M4_fwd`, `M4_halt_iff`): from the blank
  tape, the machine halts ⟺ some F-on-0 configuration has left triple
  (0, 1, 0). Note: in the zipper formulation the forward direction needs no
  entry case analysis — after the F-step, the C-config's head cell *is*
  tape[q−1] and its left list is the F-config's shifted by one, so all three
  danger components are M1's data read through `pred_C`'s F-case. M3 is
  nevertheless proved as stated (it is the human proof's route, and the
  event lists of the rule derivations use it).

### Finite.v — finite segments by kernel computation (`vm_compute`)

Each check is `seg_check n c0 c1 = true`, proved by `vm_compute`, with
`seg_check_sound` giving the semantic form (same state, same tape) and
`seg_no_halt` extracting “no halting step en route”. Negative controls were
run: off-by-one counts and wrong endpoints return `false`.

| Check | Segment | Status |
|---|---|---|
| `seg_D132_R` | D(132,66) → R in **403,455** steps (component #6) | **proved** |
| `seg_R_Isec` | R → first I-section in **150** steps (component #9) | **proved** |
| `seg_exit4`, `seg_exit4_X` | σ_re(4) → H_4 in **T(4) = 102**, exit successor X_4 at +6 (component #15, instance) | **proved** |
| `seg_exit8`, `seg_exit8_X` | σ_re(8) → H_8 in **T(8) = 2,850**, exit successor X_8 at +6 (component #15, instance) | **proved** |
| `seg_blank_S2`, `seg_S2_S4` | blank → S(2) in 197,317; S(2) → S(4) in 18 (component #1, instances) | **proved** |
| `seg_Sp2_Sp4`, `seg_Sp4_Sp6` | S′(2) → S′(4) in 18; S′(4) → S′(6) in 42 (component #4, instances) | **proved** |

### Sections.v — standard frame: five rules + REGEN (components #10, #11, #17)

Section configs `csec`/`bsec` over the single-block I⁺ frame (see the file
header for the two representation choices: C-sections parametrised by
a2 = a − 2; a continuation-style `tail` fixpoint so pair-prepending is
definitional). The only inductions are the three sweeps (`sweepA`,
`sweepB`, `sweepF`) and `rep_app`, exactly as in the hand derivations;
`probe` is the 5-step probe lemma. Proved, for all parameters in the
stated domains:

- **TDN** — cost 6, for every a2.
- **PUSH** — cost 9, g0 = S(S(S g″)) (i.e. g0 ≥ 3), a2 = S a2′.
- **POP-general** (`pop_prefix` + `pop_sweep` → `POP`) — cost 2s + 3,
  s′ = s + r₁ for every r₁ ≥ 1, s ≥ 2. This is component #17's POP-general.
- **TUP** (Phase 25; `tup_prefix` + probe + `sweepF`) — cost 2s + 6,
  s ≥ 2, first gap g₁ ≥ 3 written S(S(S g₁″)): lands the C-section with
  shuttle s′′ = s − 2, g₀′ = 2 and first pair (g₁″, r₁). With TUP, **all
  five standard rules are sound in Rocq** (component #10's rule layer).
- **Stage A** — cost 2s + 6, s ≥ 2, G ≥ 3, landing the C-section with
  g0′ = s − 1, G′ = G − 2.
- **G bookkeeping (#11) discharged**: the five statements show TDN, PUSH,
  POP and TUP preserve the terminal gap G, and Stage A sends G ↦ G − 2;
  no rule creates or destroys terminal gap otherwise. No separate lemma
  is needed beyond reading the five statements.

REGEN (component #17, completed in Phase 25) is assembled exactly as
`phase19-derivations.md` §1 decomposes it — the POP step list run to the
terminal pair, the Stage A step list at the blank end, the PUSH step
list — via three frame lemmas:

- `POP_terminal` — the POP step list at the terminal pair (pairs = [],
  G = 1): run (2s + 3) lands the *open* B-section `bsec_open (a+1) 1 (s+2)`
  (right side `0 1^{s+2}`, then blank). The blank-end forms `bsec_open`,
  `csecT`, `csecR` carry the tail beyond the working region explicitly.
- `StageA_blank` — the Stage A step list at the blank end: run (2L + 6)
  (L ≥ 2) lands `csecT A (L−1) [false]`.
- `PUSH_T` — the PUSH step list (9 steps) on the `csecT` form.
- **`REGEN`** — run (4s + 22) (bsec a 1 s [] 1) = Some (csecR a (s−1)
  [false]) for every a ≥ 0 (a2 = a − 2 encoding) and s ≥ 2: the documents'
  map (B, a, s, [1], 1) → (C, a+2, 2, [1], G = s−1), span +2, cost 4s + 22.
  One representation fact, proved as `REGEN_tape`: the landing's tape
  equals the tape of the clean section `csec a 1 2 [] (s−1)` — the
  Stage-A-at-blank probe materialises one trailing blank cell in the
  zipper's right list, carried explicitly in the tail parameter
  (r = [false]); the tapes agree at every position.

### Mirror.v — right-edge entry + mirror system (components #12, #13) — Phase 25

Mirror-frame sections over an *abstract frozen prefix*: the left list is
`repeat true b ++ P` with `P` an arbitrary list of cells, so every lemma
holds uniformly in the frozen prefix (the mirror rules never read it).
The working region `rtail pairs` ends in a run — blank beyond — with no
terminal [1;1] block (that is what distinguishes the mirror frame).
β (the left block length) is b + 2 at C-sections (`rcsec`, parametrised
by b2 = β − 2) and b at B-sections (`rbsec`). Proved, for all parameters
in the stated domains, exactly as in `rightedge-derivation.md` §2:

- **RTDN** — cost 6: (C, β, (1, r₁)::…) → (B, β, (1, r₁+2)::…).
- **RPUSH** — cost 9, β ≥ 3: creates the pair (1, 2), first gap g ↦ g − 2.
- **RPOP** — cost 2r₁ + 3 (`rpop_prefix` + `rpop_sweep`): merges the first
  two runs, β ↦ β + 1.
- **RTUP** — cost 2r₁ + 6 (`rtup_prefix` + probe + `sweepF`): lands the
  C-section with pair (r₁ − 2, 2), second gap g₂ ↦ g₂ − 2.
- **RPROBE** — cost 2r₁ + 6 (`rprobe_prefix` + `probe_blank` + `sweepF`):
  the empty-stack probe; its landing `rcsec_probe` carries the probe's
  trailing [1;1;0] tail, and `RPROBE_tape` proves its tape equals the
  documents' C-section (β + 2, pair (r₁ − 1, 2), no further pairs).
- **Invariant RI (parity layer)**: `RI_pairs` (every pair has odd gap and
  even run) is preserved by each rule — `RI_rtdn`, `RI_rpush`, `RI_rpop`,
  `RI_rtup`, `RI_rprobe` (pure list arithmetic from the rule forms; the
  β side conditions are read off the statements).
- **ENTRY (component #12)** — the right-edge entry excursion of
  `rightedge-derivation.md` §1: from the standard-frame B-section
  (B, wall 1^17 0, block B2, gap 2, shuttle s, terminal [1;1]) — encoded
  as `entry_src B2 s` — run (s + 12) lands `entry_tgt B2 s` for every
  B2 ≥ 0 and s ≥ 1 (decomposition: entry prefix (s + 2) + 3 steps + the
  5-step probe + 2 steps). `ENTRY_tape` proves the landing's tape equals
  the first mirror C-section `rcsec P s [(1, 2)]` with frozen prefix
  P = 0 1^{B2+1} 0 1^17 and β = s + 2 — i.e. the documents' entry section
  (C, β_E := s, w = (1), v = (2)) up to the materialised trailing blank.

### TokenPass.v — token pass: Cycle Lemma Γ (#14) and the exit (#15) — Phase 26

Built directly on Mirror.v's proved rules. Because the mirror rules'
landings materialise an occasional trailing blank in the zipper's right
list (the same phenomenon as REGEN_tape), all iteration is done up to
`cfg_sim` (same state, same tape at every position): `step_sim_some`,
`step_sim_none`, `run_sim`, `run_sim_transfer`, with `sim_rprobe` and
`sim_entry` transporting the RPROBE and ENTRY landings to clean section
forms. The token pass itself is formalised at the level of **B-start
words** (gap lists with all runs = 2, the joint invariant J = "all gaps
odd", `Jg`):

- **Phase and excursions**: `PHASE` (RPUSH+RTDN, cost 15) and
  `PHASE_second` (the H-type phase second at cost 9); the excursion cost
  functional `excR` with the closed form on ones-words
  (`excR_repeat1`: excR R (repeat 1 j) = 2j² + (2R+5)j + 2R + 6) and the
  excursion lemmas `EXC_TUP` / `EXC_PROBE` / `EXC_prefix` by induction on
  the merged-run list.
- **Rounds**: `ROUND_A` (type A, cost 29, Δβ = −1), `ROUND_B_TUP` and
  `ROUND_B_PROBE` (type B, cost 15 + excR 4 (1::ms)), `CLOSING_H`.
- **The composed two-round map Ψ**: `psi_run_gen` — for Jg xs with
  u = lo xs < length xs, Ψ runs in `psicost u = 2u² + 17u + 73` steps
  from the B-start (β, (3, x)) to (β + u − 1, (3, wpsi x)) with an
  arbitrary pair-suffix carried verbatim; `psi_step` packages it as a
  step relation on B-start states (S-arg b2 = word β − 3, word xs).
- **Suffix Lemma transports**: `psi_step_front` (Ψ commutes with
  appending a fixed odd tail gap — the Suffix Lemma at step level),
  `psi_step_last2f` (Ψ commutes with last-gap + 2, split case and carry
  case), packaged over orbit segments by `borbit_map`. Orbits are the
  inductive `borbit` (a chain of Ψ steps with all S-args ≥ lb), with
  `borbit_run`, `borbit_lb`, `borbit_weaken`, `borbit_trans`.
- **Orbit recursion** (`borbit_cycle`, the derivation's §5 recursion):
  cycle (2+j)'s orbit = cycle (2+j−1)'s orbit replayed with the last gap
  + 2, then the carry Ψ step at (repeat 1 j ++ [3]), then the same orbit
  at B − 1 with a 1 appended to every word — total cost `bcost (2+j)`,
  with closed form `bcost_closed` (bcost k + 2k² + 13k + 62 = 3·2^{k+3}
  for k ≥ 2).
- **Cycle Lemma Γ** (`CYCLE`): for every frozen prefix P, frame B and
  k ≥ 2 with k − 2 ≤ B,
  run (Dk k) (rcsec P (B+2) ((2k+1, 2)::[])) =
  Some (rcsec_probe P (B+2) (2k+3)), Dk k = 3·2^{k+3} − 4; `CYCLE_sim`
  gives the landing up to cfg_sim as the clean section S_{k+1}.
- **Min-β facts**: `CYCLE_H` — the tokenless home section
  H_k = rcsec P (B−(k−2)) (repeat (1,2) (k+1)) (word β = β_E − k
  exactly) is reached 29 + bcost k + 9 steps into cycle k (attainment);
  `borbit_lb` applied to `borbit_cycle` bounds every orbit B-start's
  S-arg below by B − (k−2) (the derivation-level induction passes
  through every Ψ step node), the closing B-start attains it, and the
  phase-second/excursion landings (`PHASE_second`, `EXC_prefix`) sit at
  rbsec/rcsec args ≥ the round's source S-arg. This is the derivation's
  (ii)/(iii) at section granularity.
- **Cycles 0 and 1** (`CYCLE0`, `CYCLE1`): the finite base cycles,
  costs 20 = D_0 and 44 = D_1, from RTDN/RPROBE and ROUND_B_PROBE.
- **The exit (#15)**: `Dsum` with `Dsum_closed`
  (Dsum K + 4K + 28 = 3·2^{K+3} + 4); `EXIT_iter` iterates the cycles
  from S_0 up to cfg_sim; `EXIT` — at K = β_E − 2 ≥ 2, after
  Tk K = Dsum K + 29 + bcost K + 9 steps the configuration is cfg_sim
  to H_K (rcsec arg 0, word β = 2), and 6 further steps (RTDN,
  event-clean since the run is a `Some`) land cfg_sim at
  rbsec P 0 ((1, 4) :: repeat (1, 2) K), the exit successor in shifted
  coordinates; `EXIT_time`: Tk K + 2K² + 17K + 48 = 3·2^{K+4};
  `EXIT_entry` instantiates the exit at the actual entry prefix
  P = 0 1^{B2+1} 0 1^17 via `sim_entry`. Headline checks:
  `Print Assumptions CYCLE / CYCLE_H / EXIT / EXIT_entry` all report
  **“Closed under the global context.”**

### Recoord.v — re-coordinatisation (#16) — Phase 27

The post-exit continuation of `phase19-derivations.md` §3, in three
stages, over C-sections `gcsec Q a2 g0 s pairs G` parametrised by an
abstract tail Q (`gcsec_nil`: `gcsec [] = csec`).

- **Stage 1 — PROVED** (`STAGE1`, `STAGE1_exit`): the RPOP chain from
  the exit successor. The chain lemma (induction on j) fires RPOP at
  r₁ = 2j + 4 with cost 4j + 11 and landings 2j² + 9j, closing with
  RPROBE; composed with `EXIT` via `run_sim_transfer`, `STAGE1_exit`
  gives: from any mirror C-section `rcsec P K ((1, 2)::[])` — in
  particular the entry section, at K = β_E − 2 — after
  (Tk K + 6) + (2K² + 13K + 14) steps (the Tk K + 6 being the exit
  itself) the configuration is cfg_sim to
  `rcsec P K ((2K + 3, 2)::[])` — the stage-2 source
  S_{β_E−1}(β_E) in shifted coordinates.
- **Stage 2 — instances proved, general case fenced as a hypothesis**:
  `STAGE2 B2 n` is the proposition that the second token pass (the
  Phase 17 suffix recursion on the diagonal) runs in Tk n steps from
  the stage-2 source to cfg_sim of the escape source
  `esc_cfg B2 n = rcsec (entryP B2) 0 ((3, 2):: repeat (1, 2) n)`.
  It is **kernel-verified** at the trajectory's entry parameter
  B2 = 31 for β_E ∈ {4, 6, 8} (`stage2_inst_2/4/6`, costs
  Tk 2 = 102, Tk 4 = 620, Tk 6 = 2850, by `seg_check` + `vm_compute`),
  and (Phase 28) at B2 = 31 for n = 8 and n = 10 (`stage2_inst_8/10`,
  Tk 8 = 2850, Tk 10 = 11976 steps) and at n = 2 for B2 = 15 and
  B2 = 47 (`stage2_inst_15_2`, `stage2_inst_47_2`) — the statement's
  B2-independence and n-scaling are pinned at seven points.
  The general case is a second token-pass development on the diagonal
  (same architecture as TokenPass.v: a word model, round maps, a suffix
  recursion) and is carried as the explicit hypothesis of `RECOORD2` —
  see “Remaining components” below.
  **(Phase 30: the general case is PROVED** — `STAGE2_proved` in
  Recoord.v, from `DSTAGE2` in the new file DiagPass.v (next section);
  the hypothesis is discharged and the instances remain as regression
  checks.)
- **Stage 3 — PROVED for all B2 ≥ 2** (`STAGE3`): the RPUSH escape +
  F-sweep of `phase19-derivations.md` §3, cost B2 + 11, landing the
  canonical standard-frame C-section
  `gcsec Q (L−1) (B2−2) 2 ((1,1):: repeat (1,2) (n+1)) 1` for every
  abstract tail Q, frame L ≥ 1 (the B2 = 2 case is a separate short
  chain; the sweep is `sweepF` at cost b3 + 1 plus list bridging
  `tail_rtail` / `s3R_snoc`). On the trajectory (L = 17, B2 = 31) this
  is the canonical section with a = 16 and residue ρ = B2 − 2 = 29.
- **`RECOORD2` — the conditional composition, PROVED**: for B2 ≥ 3,
  n ≥ 2, given `STAGE2 B2 n`, the full chain ENTRY-exit → stage 1 →
  stage 2 → stage 3 runs in
  (Tk n + 6) + (2n² + 13n + 14) + Tk n + (B2 + 11) steps from
  `entry_tgt (B2−1) n` to cfg_sim of the canonical section
  `csec 16 (B2−2) 2 ((1,1):: repeat (1,2) (n+1)) 1` — the standard I⁺
  frame with a = 16, s = 2, first pair (1, 1), word (1, 2)^{n+1},
  G = 1. This is the two-block (settled-frame) landing of #16; the
  composed loop map reads β′ = ρ + 2β_E + 5 off `ERA_LAW` below.
  **(Phase 30: `RECOORD2_uncond`** — the same statement with no
  hypothesis, via `STAGE2_proved`; #16's two-block landing is fully
  mechanised.)
- **The B2 convention (resolved in Phase 27)**: Mirror.v's
  `entry_src B2` carries the prefix block **S B2** (its frozen prefix is
  0 1^{B2+1} 0 1^17), whereas the documents' “B2 = 31” is the *absolute*
  second block in the mirror frame. The trajectory's ENTRY therefore
  instantiates at Mirror-B2 = 30. Recoord.v's `entryP B2` uses the
  absolute block (prefix 0 1^{B2} 0 1^17), and `RECOORD2` instantiates
  `EXIT_entry` at (B2 − 1) accordingly. Verified against the Phase 19
  segment models (the stage-3 traces `p19-esc12.cfg` / `p19-esc-b31.cfg`
  and `phase19_segment_check.py`, which build the tape with block 31).

### DiagPass.v — the diagonal token pass (#16 stage 2) — Phase 30

Stage 2 for an **arbitrary frozen prefix P**, in the documents'
descent + walk decomposition (`phase19-derivations.md` §3.2,
`phase21-derivations.md` §6). All forms were pre-verified against
the Python word models (`phase17_model.py`, `phase19_stage2.py`,
plus a dedicated recursion check for k ≤ 9) before proving.

- **The T₂ word map and the source invariant** (Part 1): `F2`
  (last gap − 2, gap 3 appended), `frontw`/`lastw`, and
  `wok w` := all gaps odd, `lo w < length w`, last gap ≥ 3, and
  (front of w not all ones ∨ last gap ≥ 5). `wok` is preserved by
  `F2` (`wok_F2`) and by `last2f` (`wok_last2f`), and `lo` is
  preserved by `F2` at `wok` words (`lo_F2`).
- **Ψ transports** (Part 2): `psi_step_shift` (Ψ is invariant under
  a uniform +1 block shift, via `psi_run_gen`), `psi_step_last2f_up`
  (the T₁ transport: `psi_step_last2f` + shift), and `psi_step_F2`
  (the T₂ transport, under `wok`; the front-all-ones case goes
  through `wpsi_app_ones` / `wpsi_F2_ones`).
- **`fchain`** (Part 3): the `borbit` analogue carrying `wok` at
  every step source, with `fchain_borbit` (to `borbit` at lb = 0),
  `fchain_trans`, `fchain_last2f_up`, `fchain_F2`.
- **The descent orbit** (Part 4): `dorbit_cycle` — for every j, an
  `fchain` from (j; [2j+3]) to (0; 1^j ++ [3]) of cost
  `bcost (2 + j)`, by induction on j: the T₁ replay of the previous
  orbit, the join Ψ step at (1; 1^j ++ [5]) (via `PSI_RUN`), and
  the T₂ replay. The cost recursion is exactly TokenPass's
  `bcost`, so `bcost_closed` applies verbatim.
- **DESC** (Part 5): for k ≥ 2 and every odd gap suffix `sfx`,
  run (bcost k + 38) from `rcsec P k ((2k+3, 2):: gpairs sfx)`
  reaches (exactly, hence cfg_sim) `rcsec P 0 (gpairs (1^k ++ [3])
  ++ gpairs sfx)` — the A-round (`ROUND_A`), the descent orbit
  with the suffix appended (`borbit_map` over `psi_step_front_list`),
  and the closing RPUSH (`PHASE_second`).
- **The walk** (Parts 6–7): `rpop_chain` (the RPOP chain with a
  general head run and tail: cost 2·R·j + 2j² + j, head R + 2j);
  `WALK` — W_i → W_{i−1} in `Dk (i−1)` steps for every i ≥ 1
  (RTDN + chain + RTUP, then: nothing at i = 1, a single
  `PHASE_second` at i = 2, `DESC (i−1)` at the grown suffix
  `1 :: sg` for i ≥ 3; the cost identity at i ≥ 3 is
  `bcost_closed`); `WALK_ITER` iterates the walk from W_j to W_0
  in `Dsum j` steps.
- **`DSTAGE2`** (Part 8): DESC(n) at the empty suffix composed
  with `WALK_ITER` at j = n: run (Tk n) from
  `rcsec P n ((2n+3, 2)::[])` reaches cfg_sim of
  `rcsec P 0 ((3, 2):: repeat (1, 2) n)`, for every P and n ≥ 2.
  `Print Assumptions DESC / WALK / DSTAGE2` all report
  **“Closed under the global context.”**

### Era.v — the era law (#18, deviation-free assembly) — Phase 27

- **`ENTRY_gen`** — Mirror.v's ENTRY generalised to an abstract
  standard-frame tail P0: from `entry_src_gen P0 a s` (the B-section
  (B, a, 2, s, []) over tail P0 ++ 0 1^{a+1} 0 1^17 ++ [1;1]) run
  (s + 12) lands `entry_tgt_gen P0 a s`, whose tape is the mirror
  C-section over the frozen prefix P0 ++ 0 1^{a+1} 0 1^17
  (`ENTRY_gen_tape`, `entry_gen_sim`); `bsec_entry_src` identifies the
  P0 = [] source with `bsec a 1 s [] 2`. Mirror's ENTRY is the case
  P0 = 0 1^17.
- **`GRIND`** — the Grind Lemma G′ in endpoint form: for every t, frame
  a2 and carried pairs P, **under the frame-floor hypothesis
  t + 1 ≤ a2**, there is a cost with
  run cost (csec a2 (2t+3) 2 P G) = Some (bsec a2 1 (2t+6) P G).
  Proof: strong induction on t (the recursion halves the gap). Base
  t = 0: PUSH + TDN + POP (costs 9 + 6 + 11). Step: prefix
  PUSH + TDN + TUP (9 + 6 + 14), an inner loop (induction on k)
  alternating `GRIND` at smaller t (the outer IH) with TUP, and a final
  `GRIND` at t − 1 + POP. The frame floor is exactly the hypothesis
  that keeps every recursive application inside its domain — the
  load-bearing content of the documents' floor clause for the era law.
  **Fenced**: the dip clause as a *sequence* statement — “during the
  grind, min a_C = a − (m−1)/2, attained only at w₀ = 1 sections” —
  is not formalised; it quantifies over the grind's internal
  rule-boundary sections, which the endpoint form does not expose.
  Route: a section-sequence formulation of the grind (an inductive
  predicate over C/B-section boundaries with the a-values recorded),
  or a prefix-quantified strengthening of `GRIND`'s induction. The era
  law below does not need it: every grind application in the era
  discharges the floor hypothesis directly.
- **`POP_CHAIN`** — the POP chain over a run list: from
  `bsec a 1 s (map (fun r => (1, r)) rs) G` with every r ≥ 1 and
  s ≥ 2, some cost reaches `bsec (a + length rs) 1 (s + rsum rs) [] G`
  (helpers `map_repeat_2`, `rsum_repeat_2` for the ones/2-runs of the
  era word).
- **`ERA_LAW` — PROVED**: for every n ≥ 1, from the canonical era entry
  `csec 16 29 2 ((1,1):: repeat (1,2) (n−1)) 1` (a = 16, residue
  ρ = 29, s = 2, word (1,2)^{n−1} after the first pair, G = 1) some
  cost reaches cfg_sim of the next era's entry mirror section
  `rcsec (0 1^{n+17}) (2n + 32) [(1, 2)]` — i.e. **β′ = 2n + 34**
  with the new frozen prefix 0 1^{β_E + 17}. Assembly: `GRIND` at
  t = 13 (the residue grind, floor 14 ≤ 16 discharged) →
  `POP_CHAIN` over the run list 1 :: 2^{n−1}, giving the REGEN source
  with **s₁ = 2n + 31** and frame a_f = n + 16 → `REGEN` (cost
  4s + 22; the landing transported to the clean csec via `REGEN_tape`)
  → TDN → the Stage-A era loop (induction on j with k + j = n + 14;
  invariant s + G = 2n + 34, so G = 2n + 30 − 2k is always even —
  **the odd-G sub-case is excluded** — each cycle Stage A + `GRIND`
  at k, floor k + 1 ≤ a_f discharged since k ≤ n + 13 < n + 16) →
  `ENTRY_gen` at P0 = []. In particular **β′ = 2n + 34 > n**: the era
  map strictly increases β, hence the span. The trajectory case is
  n = β_E with ρ = 29, giving the documents' s₁ = 2β_E + 31 and
  β′ = 2β_E + 34.

### EraGen.v — the general-residue era law (#18, ERA_GEN) — Phase 35

- **`ERA_GEN_proved` — PROVED on its domain**: Loop.v's `ERA_GEN`
  statement (the era law in ERA_LAW's shape at residue ρ) for
  every **odd ρ with 1 ≤ ρ ≤ 33** and every era parameter
  m ≥ 1: from `csec 16 rho 2 ((1,1):: repeat (1,2) (m−1)) 1`
  some cost reaches cfg_sim of `rcsec (0 1^{m+17}) (rho + 2m + 3)
  [(1, 2)]` — s₁ = ρ + 2m + 2, β′ = ρ + 2m + 5 (phase19 §2).
  Assembly = ERA_LAW's with ρ = 2t + 1: absorption (`TDN` at
  t = 0; `GRIND` at t − 1 for t ≥ 1, floor t ≤ 16 at the fixed
  frame a2 = 16) → `POP_CHAIN` over 1 :: 2^{m−1} → `REGEN` →
  TDN → the Stage-A era (induction on j with k + j = t + m;
  invariant s + G = ρ + 2m + 5, G₀ = ρ + 2m + 1 even) →
  `ENTRY_gen` at P0 = []. The two floor families (the residue
  grind at a2 = 16; the era-loop grinds at frame m + 16) give
  the **same** bound t ≤ 16, i.e. ρ ≤ 33. The frame a2 = 16 is
  not a specialisation to the trajectory: stage 3 of #16 lands
  at a = 16 for every two-block prefix, so 16 is the settled
  frame's own constant.
- **Fences (exact, machine-checked)**: ρ ≥ 35 odd — the
  residue grind's dip (ρ − 1)/2 exceeds the frame a2 = 16
  (GRIND at t − 1 = 16 would need floor 17 ≤ 16); ρ even —
  Lemma G′ is odd-only and the era's G parity is
  load-bearing (phase19 §2.4's odd-G exclusion is the ρ-odd
  hypothesis in disguise: without it G₀ is odd and the
  Stage-A era cannot land on the G = 2 entry source).
  Pre-verification (`rocq/era_gen_verify.py`, TM.v step
  semantics): the predicted boundary sequences are hit in
  order with REGEN / TDN / Stage A / ENTRY deltas equal to
  the proved costs at (ρ, m) = (29, 2) [the ERA_LAW control],
  (27, 1), (27, 2), (31, 1), (31, 2), (33, 1) [domain
  boundary, floors at equality] and (1, 2) [absorption =
  TDN, delta 6]; the absorption landing is never reached in
  20,000,000 steps at (35, 1) and (30, 1).
  (Phase 39: the ρ-even fence is a fence of this statement's
  shape — the even era law is proved on a different shape in
  EraEven.v, below; the ρ ≥ 35 fence stands in both parities,
  with the beyond-frame behaviour documented there.)

### EraEven.v — the even-residue era law (#18, even ρ) — Phase 39

- **`ERA_GEN_even` — PROVED**: for every **even ρ = 2k + 2 with
  k ≤ 16** (i.e. ρ ≤ 34) and every era parameter m ≥ 1, from
  `csec 16 rho 2 ((1,1):: repeat (1,2) (m−1)) 1` some cost
  reaches cfg_sim of `rcsec P' (2m + 2) [(1, 2)]` — s₁ = 2m + 1,
  β′ = 2m + 4, **independent of ρ**. The shape differs from
  `ERA_GEN`'s (whose landing argument is ρ + 2m + 3) because the
  mechanism differs: the absorption does not grind the residue
  into the shuttle, it **rotates** it into the frame.
- **The absorption — `EVEN_GRIND`** (floor k ≤ A at a general
  frame A): k = 0 is **`ABS2`** (ρ = 2: a 3-step excursion
  0RA/1RA/1RB onto the rotated B-section). For k ≥ 1: PUSH +
  TDN; at k = 1 the residue pair is already (2, 2) and
  **`gROT2`** closes — the TUP-prefix excursion
  (`Esc.gtup_prefix`, cost s + 2) read as a section-to-section
  rotation: `gbsec P a 1 s ((2, r):: rest) G` →
  `gbsec (0:: 1^{a+1} ++ P) s 1 r rest G`. For k ≥ 2: TUP, then
  a climb of (GRIND i; TUP) with the residue pair descending
  2k − 2, 2k − 4, …, 2 (the odd GRIND's loop with shifted
  roles; GRIND floors i + 1 ≤ A − 1 ⟸ k ≤ A), and gROT2 at the
  (2, 2) pair. Landing: `gbsec (0::1^A) (2k+2) 1 2 pairs 1` —
  near block exactly ρ, s = 2, stack and G untouched. At the
  era frame A = 16 the deepest dip reaches a2 = 16 − k; at
  k = 16 the last PUSH lands on an a2 = 0 C-section, which POP
  (not PUSH) consumes — the floor is exact.
- **The era assembly** mirrors EraGen's, over the rotated
  frame P0 = 0::1^16: **`gPOP_CHAIN`** (the frame-general POP
  chain, from Grind.v's `gPOP`) → s₁ = 2m + 1 at frame
  a_f = ρ + m → `REGEN_gen` (Grind2.v) → `gTDN` → the Stage-A
  era (induction on j with kk + j = m − 1; invariant
  s + G = 2m + 4, G₀ = 2m even for every ρ — the parity that
  the odd script borrows from ρ odd is here supplied by the
  rotation) with cycles `gSTGA` + **`gGRIND`** (the Grind
  Lemma G′ over a general frame: the mirror of Era.GRIND with
  Grind.v's `gPUSH`/`gTDN`/`gTUP`/`gPOP`; floors
  kk + 1 ≤ ρ + m + 2 are slack) → `ENTRY_gen` at P0.
- **Pre-verification** (`rocq/era_even_verify.py`, TM.v step
  semantics): the full boundary sequence is hit in order, with
  POP deltas 2s + 3, REGEN delta 4·s₁ + 22, TDN delta 6,
  Stage-A deltas 2s + 6 and ENTRY delta s_fin + 12 all exact,
  at (ρ, m) = (2, 1) [66 steps], (2, 4), (4, 4), (6, 3),
  (10, 2), (28, 5), (30, 4) [393,555 steps] and (34, 4)
  [1,573,191 steps, domain boundary: the dip touches
  a2 = 0 exactly at a PUSH landing]; the absorption climb is
  checked separately at (10, 2) and (30, 2) (every GRIND/TUP
  boundary). **ALL CHECKS PASS.**
- **Fence — ρ ≥ 35, both parities** (`rocq/era_fence35_verify.py`):
  the era frame a2 = 16 is fixed by stage 3 of #16, and beyond
  it the machine's behaviour is not one uniform family:
  ρ = 35 absorbs (step 3,145,681) on `bsec 17 1 39` — a
  sub-frame edge excursion grows the frame by one, s = ρ + 4,
  and the following era would have G₀ odd (Stage-A parity
  obstruction); ρ = 37, 39, 41 absorb by rotation on the
  two-block frame (38|17), s = ρ − 33; ρ = 36 rotates to
  (37|17), s = 2; ρ = 38, 40 show no absorption landing of
  either form within 60,000,000 steps. A mechanisation would
  need a sub-frame edge-grind theory (C-sections at a2 = 0:
  their excursion step lists and landings) that the current
  vocabulary does not contain. In Loop.v, B2 ≥ 37 therefore
  remains on the conditional `SETTLED_ITER_GEN`.

### Esc.v — single-block escape pieces (of #19's re-formation) — Phase 27

The ESC family of `phase20-derivations.md` / `phase21-derivations.md`
(the single-block, iteration-2 frame of #16). Delivered pieces:

- **`POP2` — PROVED, fully general**: the transfer rule of phase21
  §1.1, over an abstract frozen prefix P (`gbsec`): from
  (B, P, a, g₀ = 1, s = S s′, pairs (2,2) :: (1, S r₂′) :: rest, G)
  run (S s′ + 9) lands (B, 0 1^{a+1} P, S(S s′), 1, (1, r₂′ + 3) :: rest,
  G) — via the prefix-general TUP `gtup_prefix` (a copy of Sections'
  `tup_prefix` proof over the abstract prefix) plus 7 steps. Verified
  against the Python model for all rest/G including the boundary
  cases (the documents' side conditions are not needed).
- **`PROBE_PREFIX` — PROVED**: the probe prefix E1–E5 (phase20
  theorem P20.1): from `esc_src (l + 7) m` (the ESC source
  (C, [0] 1^L, right 1 1 0³ 1 1 RT(m)), L = l + 7, m = β − 2) run
  (L + 42) lands `e5form (S l) m` exactly. The five excursions are
  proved individually (E1's F-sweep via `sweepF`; E2–E5 by direct
  computation on the exposed forms). Domain note: the documents
  state L ≥ 8; the mechanised proof covers L ≥ 7 — the binding
  constraint is E5, whose excursion pattern needs the e4form zero
  run ≥ 3 (checked against the model: at run 2 the excursion leaves
  the E5 pattern).
- **`PROBE_PREFIX_sim` — PROVED**: the landing is cfg_sim to the clean
  C-section `csec 3 1 2 ((L−6, 2):: (1,1):: repeat (1,2) (β−1)) 1`
  (via the right-side identity `e5form_right` and the left-side
  `nth_app_false`).
- **Not delivered here**: the ESC-family era law β_next = 2β + 4.
  Its grind is G″ (#19), an induction over the deviation system, not
  over the five standard rules. **Delivered in Phase 29** (Grind2.v,
  for R ≤ 10; the R ≥ 12 re-basing segment stays fenced — see
  “Remaining components”).

### Dev.v — the deviation step lists (#19) — Phase 28

Every step list of `phase21-derivations.md` §§1–5, proved for **all**
parameters (abstract pair lists, terminal gap G, and frame tails), in
the absolute-coordinate style of Sections.v/Recoord.v. All were
pre-verified against a Python zipper tracer (`rocq/trace_dev.py`)
before formalisation.

- **Chain units**: `gturn` (the B-section turn closing a TRANS2 chain:
  sweepB + the landing step, cost r + 1), `gunit2` / `gunit2_mk` (the
  gap-1 transfer unit, cost r₁ + 2), `gtup_prefix_mk` (the folded-form
  variant of Esc.v's `gtup_prefix`).
- **PUSHX**: `PUSHX_core` (the uniform 20 steps from
  (C, pb = (), a = 2, s = 2, [3]+W) to (B, 0, 5, [1, g−2]+W, [2]+R),
  for all g ≥ 3) and `PUSHX` (the g = 3 closing via POP, total 33,
  landing (B, 1, 7, W, R)); `PUSHX_TUP` (the general-g follow-on: at
  g ≥ 5 the core landing continues by TUP, = Sections.v's `TUP`
  instantiated). PUSHX is a pb = () rule — its excursion reads the
  prefix; with a nonempty prefix the dispatch is PX2A/PX2B below.
- **PX2A**: `PX2A` (two-block prefix, b ≥ 3: cost b + 11, landing
  (C, pb[:-2], p + 1, 2, [b−2, 1, 1, 1] + W, [1, 2, 2] + R)) via
  `PX2A_chunkA` + `sweepF`; `PX2A_b2` (the b = 2 special form: cost
  23, landing (B, pb[:-2], p − 1, 5, [1, 1, 1] + W, [2, 2] + R)).
- **PX2B** (single prefix block): rows b = 2 (cost 43), 3 (38), 4 (29),
  5 (44), 6 (49) — all by direct computation with abstract pairs/G;
  the b = 4/5/6 landings are also stated in clean `gbsec` form
  (`PX2B_b4'/b5'/b6'`; the trailing blank the excursion materialises
  is the empty prefix block [0]). The b ≥ 7 row is Esc.v's
  `PROBE_PREFIX` (Phase 27), not redone.
- **CGAP2**: `CGAP2_probe` (4 steps, frame gain [a−2], new interface
  block 5), `CGAP2_pop` (6 steps) and `CGAP2_push` (9 steps), composed
  as `CGAP2_pop_total` (total 10) and `CGAP2_push_total` (total 13) —
  the documents' totals confirmed (the F-2 erratum concerns only the
  recursive re-probe accounting, whose first re-probe is the same
  probe lemma at the shifted frame).
- **TRANS2 / TUP2 chains**: `TUP2_1` (chain k = 1, all r₁: cost
  s + 2r₁ + 8, via `gtup_prefix` + `tup2_inner` + `tup2_probe` +
  `sweepF`); `TRANS2_1` (turn k = 1, all r₁ — the generalisation of
  Esc.v's `POP2`, which is its r₁ = 2 case); `TRANS2_2` (turn k = 2:
  two `gtup_prefix` units + `gunit2_mk` + `gturn`, landing frame
  gains [a+1, s+1] and shuttle r₂ + r₃). Era grinds have k ≤ 2
  (phase21 §6), so these are the chain forms the era system uses.
- **TUP2 defect (k = 1, r₁ = 1)**: `TUP2_defect` — total cost s + 23,
  assembled as `gtup_prefix` + `defect_merge` (7 steps) +
  `defect_fstep` + `TAIL13` (the 13-step tail from the post-F gcsec
  (g0 = 0, s = 2, pair gap w₂ − 2)). **The landing is the
  machine-corrected form** (C, pb + [a+1], s + 1, 2,
  [3, w₂ − 4] + w[3:], [r₂] + r[2:], G): the documents' §4 row
  ([w₂ − 2, 1] + w[3:]) agrees only at w₂ = 5 and is wrong for
  w₂ ≥ 6 — finding **F-3**, recorded as a dated erratum in
  `phase21-derivations.md` §4. The defect is era-unreachable (§8);
  the k ≥ 2, r_k = 1 stage-2 shapes remain fenced exactly as in the
  documents.

### Grind.v — frame-general lists, the word model, G″ pieces — Phase 28

- **Frame-general step lists** (Part 1): the five standard rules and
  CGAP2 over an abstract frozen prefix (`gcsec`/`gbsec` forms):
  `gTDN`, `gPUSH` (both by direct computation), `gPOP`
  (`gpop_prefix` + `gpop_sweep`, adapting Sections.v's POP proof),
  `gTUP` (`gtup_prefix3` + probe + `sweepF`), `gSTGA`
  (`gstageA_prefix` + `sweepA` + probe + `sweepF`), and
  `gCGAP2_probe/pop/push` with totals. These are the bridges the word
  model needs; PUSHX and REGEN have no such generalisation (PUSHX
  reads the prefix by design; REGEN's blank-end components
  POP_terminal/StageA_blank/PUSH_T are bsec-form — route: re-prove
  them over `gbsec` open forms).
- **The word model** (Part 2): `hsec` (C/B sections with prefix
  blocks as a nearest-first list of lengths, encoded to the raw
  zipper tail by `enc`) and the inductive `hstep` with **20
  constructors** = the phase21 §1 dispatch (TDN, PUSH, PUSHX at
  pb = (), PX2A, PX2A at b = 2, PX2B rows, CGAP2 pop/push, POP, TUP,
  STGA, REGEN at pb = (), TRANS2 turns k = 1/2, TUP2 k = 1, the TUP2
  defect). **`hstep_sound` — PROVED**: every `hstep` is realised by a
  machine run between the encoded configs (exactly, except REGEN
  whose machine landing is the tape-equal `csecR`, composed via
  `REGEN_tape`); **`hsteps_sound`** lifts this to step sequences via
  TokenPass.v's `run_sim_transfer`.
- **G″ pieces** (Part 3): `grind_prefix` — the forced prefix
  [TDN, TUP, PUSH, TDN, POP] of phase21 §7 as an `hsteps` chain:
  (C, pb, a₂ ≥ 1, [1, R] + W) → (B, pb, a₂, 6, [1, R−2] + W) for
  R ≥ 3, all frames; `grind_prefix_dev` — the dip-bottom deviation
  (a₂ = 0, pb = ()): [TDN, TUP, PUSHX] → (B, (), 1, 7, [1, R−2] + W).
  **`pred_cases` — PROVED**: a case analysis on `hstep` showing the
  only producers of a PUSH-at-a=2 source (HC with a₂ = 0, s = 2,
  g₀ ≥ 3) are TUP (source shuttle = g₀ + 2), STGA (source shuttle
  = g₀ + 1, empty pairs), PX2A (over a 0-block, frame block
  = g₀ − 1), and the TUP2 defect at g₀ = 3. The documents'
  Predecessor Lemma is then exactly the pair of invariant
  obligations: in an era grind (i) the TUP/STGA producers above
  have source shuttle exactly 4, and (ii) PX2A does not occur —
  both are consequences of the era stack invariant, whose
  preservation induction is the remaining G″ work (below).

### Grind2.v — G″ endpoint induction and the ESC-era law (#19) — Phase 29

All section forms were pre-verified against `phase21_model.py` /
`phase20_grind.py` before proving (the round decomposition of the
clean grind, `GRIND_dev(t)`'s shifted landing, the transfer/tail
bookkeeping s_regen = 2β + 1).

- **`hGRIND` — PROVED**: the word-level Grind Lemma G′ (Era.v's
  `GRIND` transplanted to `hstep`): for t + 1 ≤ a2, every pb, P, G,
  `hsteps (HC pb a2 (2t+3) 2 P G) (HB pb a2 1 (2t+6) P G)`. Same
  strong induction (prefix PUSH+TDN+TUP, loop of GRIND/TUP, final
  GRIND + POP).
- **`hGRIND_dev` — PROVED**: the deviated Grind Lemma G′ at the
  boundary frame a2 = t, pb = []:
  `hsteps (HC [] t (2t+3) 2 P G) (HB [] (t+1) 1 (2t+7) P G)` for all
  t, P, G. The recursion mirrors `hGRIND` exactly (its loop sub-calls
  are the clean `hGRIND` at frame t − 1, floors discharged from the
  loop equation); only the final spine call is `hGRIND_dev` again,
  and the base case t = 0 is the single `hPUSHX` step. Exactly one
  PUSHX occurs, on the final spine (model-checked at t = 0..3: rule
  counts 1, 5, 13, 29). This is obligation (c) in this regime: the
  PUSHX landing's continuation is the deviated grind itself, and the
  (+1, +1) landing shift is absorbed by the tail — the human proof's
  finite check is not needed here.
- **Obligation (b), clean regime — `GG_clean` PROVED**: rounds
  `grind_round` (TUP + `hGRIND(j)`) iterated by `GG_rounds` over
  Grind.v's `grind_prefix`: for R = 2m + 4 and m + 1 ≤ a2, every pb,
  P, G, `hsteps (HC pb a2 1 2 ((R, 2) :: P) G)
  (HB pb a2 1 (R + 2) ((2, 2) :: P) G)` — the G″ endpoint (transfer
  source) in the deviation-free regime.
- **`ESC_GRIND_10` — PROVED**: the R = 10 grind at the ESC frame
  a2 = 3: prefix + clean rounds 1–2 + round 3 = TUP +
  `hGRIND_dev(3)`, landing the transfer source
  `HB [] 4 1 13 ((2, 2) :: P) G` (the deviated (+1, +1) shift
  visible in a and s).
- **Transfer tail — `TAIL` PROVED**: `pop_chain_h` (the word-level
  POP chain) composed with `hTRANS2_1` (POP2): from the transfer
  source `HB pb a 1 s ((2, 2) :: (1, 1) :: (1, 2)^{β−1}) 1`, every
  s ≥ 1, β ≥ 1, the chain reaches the REGEN source
  `HB (S a :: pb) (s + β) 1 (2β + 1) [] 1` — s_regen = 2β + 1 and
  the frame inequality β ≤ a_final = s + β used by the era tail.
- **`ESC_TO_REGEN` — PROVED**: the ESC grind endpoint for
  R ∈ {2, 4, 6, 8, 10} (R = 2 by TDN alone; R = 4, 6, 8 by
  `GG_clean` at floors 1, 2, 3 ≤ 3; R = 10 by `ESC_GRIND_10`),
  composed with `TAIL`.
- **`REGEN_gen` — PROVED**: Sections.v's REGEN step list over an
  abstract frozen prefix (`POP_terminal_gen`, `StageA_blank_gen`,
  `PUSH_T_gen` over `gbsec` open forms), with `REGEN_gen_sim`
  transporting the `gcsecR` landing to the clean `gcsec` form (the
  route named in Phase 28's Grind.v summary).
- **`ERA_TAIL` — PROVED**: the era tail over an abstract frame:
  from `HB pb a 1 (2β + 1) [] 1` with β ≥ 2 and β − 1 ≤ a,
  `REGEN_gen` + TDN + the Stage-A era loop (`era_cycle` = STGA +
  `hGRIND`, iterated by `era_loop`) + Era.v's `ENTRY_gen` reach
  cfg_sim of `rcsec (0 :: 1^{a+1} ++ enc pb) (2β + 2) [(1, 2)]`.
- **`ESC_ERA_LAW` — PROVED for R ∈ {2, 4, 6, 8, 10}**: for β ≥ 2,
  from Esc.v's ESC source `esc_src (R + 6) (β − 2)`, some cost
  reaches cfg_sim of the mirror section with b2 = 2β + 2 — i.e.
  **β_next = 2β + 4** in the rcsec convention (β = b2 + 2),
  mirroring `ERA_LAW`. Assembly: `PROBE_PREFIX` +
  `PROBE_PREFIX_sim` → `ESC_TO_REGEN` (via `hsteps_sound`) →
  `ERA_TAIL` (composed via `run_sim_transfer`).
- **Obligation (a) — DISCHARGED for the grind chains**: `grind_inv`
  (B-sections at a = 0: head pair (w, r) has s + w ≤ 7 — the dip
  budget, saturated exactly by the deviated spine — gap-2 heads
  have run 2, the empty stack has s ≤ 3; C-sections at a2 = 0 with
  g0 ≥ 3 have pb = []), **`PRED_inv` — PROVED**: by case analysis
  on Grind.v's `pred_cases`, any `hstep` respecting `grind_inv` at
  both ends and landing on a PUSH-at-a=2 source forces g0 = 3,
  pb = [], and a TUP producer with source shuttle exactly 4 — the
  STGA producer contradicts the empty-stack clause, PX2A the
  frame clause, the TUP2 defect the gap-2/run clause. This is
  `pred_cases`' two obligations. **`PUSHX_only` — PROVED**: at
  `HC [] 0 3 2 pairs G` the only applicable constructor is
  `hPUSHX`. The invariant is threaded through every grind chain:
  `hstepsP` (invariant-respecting `hsteps`) versions `hGRIND_P`,
  `grind_prefix_P`, `grind_round_P`, `GG_rounds_P`, `GG_clean_P`,
  `hGRIND_dev_P`, `ESC_GRIND_10_P` are all proved, so every section
  of those chains satisfies `grind_inv` and `PRED_inv` applies to
  every step.
- **Fenced**: the R ≥ 12 ESC grind (the re-basing segment) — see
  “Remaining components” for the precise statement (`REBASE`),
  obstruction and route.

### Grind3.v — REBASE and the ESC-era law for R ≤ 40 (#19) — Phase 31

All section forms were pre-verified against `phase21_model.py`
before proving (the segment boundaries at R ∈ {12, 14, 16, 20, 22
(β = 7), 28, 38 (β = 3), 40}, and the F-4 fence check at R = 14, 18).

- **`REBASE_core` — PROVED** (no hypotheses): for every u, P, G,
  `hsteps (HC [] 4 12 2 ((u, 2) :: P) G)
  (HB [] 4 1 13 ((2, 2) :: (u, 2) :: P) G)` — PUSH + TDN + TUP, then
  `hGRIND` 0, TUP, `hGRIND` 1, TUP, `hGRIND` 2, TUP, `hGRIND_dev` 3,
  with the pair (u, 2) carried verbatim in the grind lemmas' stack.
  `REBASE_core_P` threads `grind_inv` (every boundary frame has
  a, a2 ≥ 1, so the `_pos` lemmas discharge it).
- **`REBASE` — PROVED**: for u ≥ 3, one closing `hTUP2_1`
  (r₁ = 2, w₂ = u) lands the fenced target
  `HC [5] 13 1 2 ((u − 2, 2) :: P) G` — from the F-4-corrected
  source (g0 = 12, not the fence's 11). `REBASE_P` threaded.
- **`ESC_GRIND_BIG` — PROVED**: for every R ≥ 12, P, G,
  `HC [] 3 1 2 ((R, 2) :: P) G → HC [] 4 12 2 ((R − 10, 2) :: P) G`
  (grind prefix + clean rounds 1–2 + TUP + `hGRIND_dev` 3 + TUP —
  the `ESC_GRIND_10` pattern at general R). `ESC_GRIND_BIG_P`
  threaded.
- **Endpoints — PROVED**, in `ESC_TO_REGEN`'s form (∃ pb a, the
  chain to `HB pb a 1 (2β + 1) [] 1` with β ≤ a):
  `ESC_TO_REGEN_12` (`REBASE_core` at u = 2, then `hTRANS2_2`
  consuming ((2, 2), (2, 2), (1, 1)) and `pop_chain_h`, landing
  `HB [14; 5] (β + 2) 1 (2β + 1) [] 1`); `ESC_TO_REGEN_14`
  (`REBASE` at u = 4, TDN, `TAIL`); `ESC_TO_REGEN_BIG`
  (R = 2m + 16, m ≤ 12: `REBASE` at u = 2m + 6, `GG_clean` at
  (pb = [5], a2 = 13) — floor m + 1 ≤ 13 — then `TAIL`).
- **`ESC_ERA_LAW_31` — PROVED for every even R ≤ 40**: the Phase 29
  era-law assembly factored as `ESC_ERA_LAW_of` (any endpoint in
  `ESC_TO_REGEN` form with β ≤ a yields the era law), applied to
  the Phase 29 endpoints (R ∈ {2, 4, 6, 8, 10}, via
  `ESC_ERA_LAW` itself) and the three new ones. β_next = 2β + 4
  now covers R ∈ {2, 4, 6, 8, 10, 12, 14} ∪ {2m + 16 : m ≤ 12} —
  every even R ≤ 40.
- **Fenced**: the second re-basing, R ≥ 42 — see “Remaining
  components” for the precise statement, obstruction and route.
  **(Phase 33: DONE for R ≤ 114 — Grind4.v, next section; the
  fence moves to R ≥ 116.)**

### Grind4.v — the second re-basing and the ESC-era law for R ≤ 114 (#19) — Phase 33

All section forms were pre-verified in an hstep-level simulator
mirroring Grind.v's 20 constructors exactly (validated against
the proved `hGRIND_dev` t = 0..3 chains, `REBASE_core` = 60
steps, `GG_clean` R₂ = 28 = 32,765 steps, `hGRIND` t = 12 at
a2 = 13 = 16,383 steps), and against `phase21_model.py` traces
of the re-based grind at R₂ ∈ {30, 32, 34, 40, 52, 64} (exactly
one PX2B deviation in each; min PUSH a = 3 in model coords).

- **`hGRIND_dev5` — PROVED**: the deviated grind at pb = [5],
  route (a) of the Phase 31 fence. Two-case landing:
  `hGRIND_dev5_0` (t = 0: the single `hPX2B5` step, landing
  `HB [0] 4 1 4 ((1, 1) :: (1, 2) :: (1, 2) :: P) G)`) and
  `hGRIND_dev5` (t ≥ 1: `hsteps (HC [5] t (2t+3) 2 P G)
  (HB [0] (t+4) 1 (2t+3) ((1, 2) :: (1, 2) :: (1, 2) :: P) G)`,
  strong induction mirroring `hGRIND_dev` — clean `hGRIND`
  loop at frame t − 1, spine the t − 1 instance at stack
  ((1, 2) :: P), closing POP consuming the head pair; step
  counts 2^{t+2} − 3, same as `hGRIND_dev`).
- **`round13_dev5` + `pop3_12` — PROVED**: round 13 of the
  re-based grind (TUP into the boundary grind + `hGRIND_dev5`
  13), and the three POPs absorbing the (1, 2) extras, landing
  `HB [0] 20 1 35 ((R₂ − 28, 2) :: P) G`.
- **`hGRIND_even` — PROVED**: the even-g0 grind
  `hsteps (HC pb (S a2) (2t+4) 2 P G)
  (HB pb a2 1 (2t+4) ((2, 2) :: P) G)` for t ≥ 1, t ≤ a2
  (PUSH + TDN + TUP, a loop of `hGRIND` i + TUP reaching
  g0 = 2t + 1 over the (2, 2) pair, spine `hGRIND` (t − 1)) —
  the phase-2 continuation at R₂ ≥ 32 (g0 = 34 at a2 = 20).
- **`rounds_from6` / `rounds_from4` — PROVED**: generalised
  round chains. `rounds_from6` iterates `grind_round` from
  shuttle 2j0 + 6 with an arbitrary residue g (GG_rounds fixes
  g = 2m + 2); `rounds_from4` iterates from shuttle 2j0 + 4
  with the **exact** floor j0 + m ≤ a2 (round j calls
  `hGRIND` j at frame a2) — phase 3 at a2 = 34 reaches
  R₃ ≤ 70.
- **Endpoints — PROVED**, in `ESC_TO_REGEN` form:
  `ESC_TO_REGEN_42` (the POP×3 landing is TAIL's source;
  pb = [21; 0], a = 35 + β); `ESC_TO_REGEN_44` (TUP +
  `hGRIND_even` 15 + `hTRANS2_2` + `pop_chain_h`;
  pb = [35; 20; 0], a = β + 2); `ESC_TO_REGEN_BIG2`
  (R = 2m + 46, m ≤ 34: even grind + `hTUP2_1` re-basing to
  pb = [20; 0], a2 = 34 + TDN + `rounds_from4` + `hTRANS2_1`
  + `pop_chain_h`; pb = [35; 20; 0], a = 2m + β + 4).
- **`ESC_ERA_LAW_33` — PROVED**: β_next = 2β + 4 for
  R = 42, R = 44 and R = 2m + 46 (m ≤ 34) — every even R
  with 42 ≤ R ≤ 114 — via `ESC_ERA_LAW_of`.
  **`ESC_ERA_LAW_114` — PROVED**: the combined law (Phase
  31's range together with Phase 33's): **every even
  R ≤ 114**.
- **Not threaded**: the new chains are proved at `hsteps`
  level only (no `hstepsP` versions). The era law does not
  need them — `grind_inv` threading was Phase 29's discharge
  of the Predecessor obligations for the chains those phases
  built; the Phase 33 chains are constructive `hstep`
  sequences, sound by `hstep_sound`.
- **Fenced**: the third re-basing, R ≥ 116 — see “Remaining
  components” for the precise statement, obstruction and
  route.

### Grind5.v — the third re-basing's dip bottoms and the [0] deviated grind — Phase 36

- **`PX2A0` — PROVED (Dev.v)**, for all parameters: with
  b = S (S (S (S (S b′′)))) (i.e. b ≥ 5),
  `run (b′′ + 37) (gcsec (false :: repeat true b ++ [false]) 0 3 2 P G)
  = Some (gbsec [false] 3 1 2 ((S b′′, 2) :: (1, 1) :: (1, 2) ::
  (1, 2) :: P) G)` — cost b + 32. Proof: `PX2A_chunkA` at
  p = 0 (the chunk is stated for general p) + `sweepF` +
  `PX2A0_tail`, a fixed 23-step computation (kernel-checked
  with symbolic b′′: the tail never reads more than the two
  exposed zeros of the swept region). Derived by zipper
  tracing; verified at b ∈ {5, 6, 7, 8, 10, 12, 16, 20, 24,
  30} and at stack/G variations — first landing at cost
  b + 32, no intermediate canonical section
  (`rocq/hsim36.py`). The small rows were also traced
  (not mechanised): b = 4 → cost 22, landing
  `HB [0] 3 1 2 ((1, 1) :: P) G`; b = 3 → cost 25, landing
  `HB [] 0 1 5 ((1, 1) :: (1, 2) :: (1, 2) :: P) G`.
- **`PX2B0` — PROVED (Dev.v)**, for all parameters:
  `run 20 (gcsec [false] 0 3 2 P G)
  = Some (gbsec [] 0 1 5 ((1, 2) :: P) G)`, by kernel
  computation; the following `hPOP` (13 steps) gives the
  PUSHX-shaped landing `HB [] 1 1 7 P G` — the same
  20 + 13 split as `PUSHX_core` + POP, over the [0]
  prefix instead of the empty one.
- **Word model (Grind.v)**: constructors **`hPX2A0`**
  and **`hPX2B0`** appended to `hstep`, with their
  `hstep_sound` cases (costs b′′ + 37 and 20);
  `pred_cases` is unchanged in content — both new targets
  are B-sections, so their inversion cases die by
  discrimination, as the rebuild confirms.
- **`hGRIND_dev0` — PROVED (Grind5.v)**: the deviated
  Grind Lemma G′ at the boundary frame a2 = t at
  pb = [0]: `HC [0] t (2t + 3) 2 P G` →
  `HB [] (S t) 1 (2t + 7) P G`. The proof is
  `hGRIND_dev`'s recursion verbatim (PUSH / TDN / TUP /
  clean-`hGRIND` loop at frame t − 1 / spine / closing
  POP) with base case `hPX2B0` + `hPOP`; pre-verified
  rule counts 2, 6, 14, 30, 62 = 2^(t + 2) − 2 at
  t = 0..4, exactly one PX2B0 and no PUSHX.
- **`PX2A0_dip34` — PROVED (Grind5.v)**: the Phase 33
  fence shape itself — `hPX2A0` at b′′ = 15 over the
  stack `repeat (1, 2) 34 ++ ((2, 2) :: Pe)`, landing
  `HB [0] 3 1 2 ((16, 2) :: (1, 1) :: (1, 2) :: (1, 2)
  :: (1, 2)^34 :: (2, 2) :: Pe) 1`. The dip bottom of
  the R = 116 boundary grind is no longer a dead end in
  the word model.
- **Not closed** (at Phase 36): the deviated grind at
  pb = [20; 0] (the phase-3 boundary grind itself) and
  the R ≥ 116 ESC-era law — **both closed in Phase 37**
  (Grind6.v, next section). Loop.v was unchanged in
  Phase 36: no H_LOOP instance was newly discharged.

### Grind6.v — the merged unwind and the ESC-era law to R ≤ 268 — Phase 37

- **`rounds_from4g` — PROVED**: phase-3/5 rounds with
  a general residue (grind_round j0 … j0 + m − 1,
  floors j0 + m ≤ a2, residue g ↦ g − 2m).
- **`pop_chain_h_app` — PROVED**: the POP chain over
  `repeat (1, 2) m ++ rest` with a carried rest
  (pop_chain_h is the rest = [] case).
- **`DEV20_step` / `DEV20_DESCEND` — PROVED**: the
  descent of the deviated grind at pb = [20; 0] to its
  dip bottom `HC [20; 0] 0 3 2 (repeat (1, 2) t ++ P) G`
  (one level = PUSH + TDN + TUP + the clean hGRIND
  loop, the first four blocks of hGRIND_dev0's S-case
  at pb = [20; 0]; then induction on t).
- **`GRIND16_A`…`GRIND16_E`, `GRIND16_MID` — PROVED**:
  the (16, 2) grind at ([0], 3) over an arbitrary
  carried rest: A = TUP + grind_prefix + clean rounds
  1–2; B = TUP + hGRIND_dev0 3 (the boundary round);
  C = TUP + PUSH + grind_prefix + clean rounds 1–2
  (the second G″ grind); D = TUP + hGRIND_dev 3;
  E = TUP2_1 + TDN; then TRANS2_1 over the spine head
  and pop_chain_h_app, landing
  `HB [14; 5] (n + 7) 1 (2n + 7) Rest 1` for spine
  length n.
- **`PHASE3_DEEP` — PROVED**: for R = 2m + 46,
  m ≥ 35, the ESC grind source reaches
  `HB [14; 5] 41 1 75 ((2m − 68, 2) :: Pe) 1`
  (BIG2's prefix, 34 phase-3 rounds via
  rounds_from4g, the final TUP, DEV20_DESCEND 34,
  hPX2A0, GRIND16_MID at spine 34).
- **`ESC_TO_REGEN_116` / `_118` / `_120` /
  `ESC_TO_REGEN_BIG3` — PROVED**: the endpoints at
  m = 35 (TAIL), m = 36 (TUP + hGRIND_even 35 +
  TRANS2_2 + pop_chain_h), m = 37 (TUP + hGRIND_even
  35 + TUP2_1 + TDN + TAIL) and 38 ≤ m ≤ 111
  (rounds at ([41; 14; 5], 74) + TUP + hGRIND
  (m − 38) + TAIL), each landing
  `HB pb a 1 (2β + 1) [] 1` with β ≤ a.
- **`ESC_ERA_LAW_37` / `ESC_ERA_LAW_268` — PROVED**:
  via ESC_ERA_LAW_of, the ESC-era law
  β_next = 2β + 4 for R ∈ {116, 118, 120} ∪
  {2m + 46 : 38 ≤ m ≤ 111}, and combined with
  ESC_ERA_LAW_114 for **every even R ≤ 268**.
- **Loop.v**: `ESC_ITER_268` / `ESC_ITER_268_step`
  discharge H_LOOP's ESC instances for
  116 ≤ R ≤ 268. **Fenced at Phase 37**: R ≥ 270
  (m ≥ 112) — phase 5's final grind becomes a
  boundary grind at pb = [41; 14; 5] (a phase-6
  deviation); **discharged in Phase 38** (Grind7.v
  below, `ESC_ITER_602` in Loop.v).

### Grind7.v — the phase-6 merged unwind and the ESC-era law to R ≤ 602 — Phase 38

The phase-6 boundary grind (final grind at
t = a2 = 74 over the passenger residue
((2m − 222, 2) :: Pe), pb = [41; 14; 5]) and its
continuation, assembled explicitly. Pre-verified
in `hsim38.py` (see the Phase 38 summary at the top
of this file).

- **`LOOPN` — PROVED** (new general tool): the
  truncated grind loop — cnt iterations of
  (hGRIND i + hTUP) from HC pb a2 (2i + 3) 2
  ((g, 2) :: P) to HC pb a2 (2(i + cnt) + 3) 2
  ((g − 2·cnt, 2) :: P), under i + cnt ≤ a2 and
  2·cnt + 1 ≤ g. The partial form of hGRIND's
  internal (local) countdown loop.
- **`DIPDESC` — PROVED** (new general tool): the
  boundary descent at t = a2 — for every t, every
  prefix pb and every stack P,
  HC pb t (2t + 3) 2 P → HC pb 0 3 2
  ((1, 2)^t ++ P), with **no floor hypothesis**.
  Proof: PUSH/TDN/TUP, LOOPN (t − 1) (the loop is
  frame-truncated by exactly the amount that
  grinds the pushed pair (2t − 1, 2) to (1, 2)),
  then the induction hypothesis at the next level.
  Sibling boundary forms: hGRIND (t + 1 ≤ a2,
  clean) and hGRIND_dev0 (pb = [0]).
- **`GRIND39_MID` — PROVED**: the continuation
  grind at ([5], 13), g0 = 39, over an arbitrary
  carried rest: HC [5] 13 39 2 ((1, 1) :: (1, 2)
  :: (1, 2) :: (1, 2)^n ++ Rest) →
  HB [19; 0] (36 + n) 1 (17 + 2n) Rest. Segments:
  PUSH/TDN/TUP, LOOPN 12, DIPDESC 12 (the
  segment's own dip at ([5], 0, 3)), hPX2B5,
  POP ×15 (one (1, 1) + pop_chain_h_app 14), hTUP,
  hGRIND_even 14, hTUP2_1, grind_prefix,
  grind_round 1, grind_round 2, POP ×4 and the
  spine pop_chain_h_app. Word boundaries verified
  at (n, β) ∈ {(0, 2), (2, 2), (3, 3)} (98,338
  rules at n = 0), word/machine boundary agreement
  at (0, 2) (1,180,078 machine steps).
- **`TAIL2` — PROVED**: the TRANS2_2 tail at a
  ((2, 2) :: (2, 2) :: Pe) section:
  HB pb a 1 (S s0) ((2, 2) :: (2, 2) :: Pe) →
  HB (S (S s0) :: S a :: pb) (β + 2) 1 (2β + 1) [].
- **`PHASE6_PREFIX` / `PHASE6_TO_MID` — PROVED**:
  the common chains. PHASE6_PREFIX (m ≥ 37):
  PHASE3_DEEP + TUP + hGRIND_even 35 + hTUP2_1 +
  hTDN → HB [41; 14; 5] 74 1 4 ((2m − 72, 2) :: Pe).
  PHASE6_TO_MID (m ≥ 112): + the maximal 74 clean
  rounds (rounds_from4g, floor met exactly), the
  final TUP, DIPDESC 74, hPX2A and GRIND39_MID →
  HB [19; 0] 110 1 165 ((2m − 222, 2) :: Pe).
- **Endpoints — PROVED**: `ESC_TO_REGEN_112`
  (m = 112: TAIL; pb = [111; 19; 0], a = 165 + β);
  `ESC_TO_REGEN_113` (m = 113: TUP + hGRIND_even
  80 + TAIL2; pb = [165; 110; 19; 0], a = β + 2);
  `ESC_TO_REGEN_114` (m = 114: TUP + hGRIND_even
  80 + hTUP2_1 + hTDN + TAIL; a = 4 + β);
  `ESC_TO_REGEN_BIG6` (115 ≤ m ≤ 278: + rounds at
  ([110; 19; 0], 164), count m − 115, a final
  hGRIND (m − 115) and TAIL; a = 2m − 224 + β).
- **`ESC_ERA_LAW_38` / `ESC_ERA_LAW_602` —
  PROVED**: via ESC_ERA_LAW_of, the ESC-era law
  β_next = 2β + 4 for R ∈ {270, 272, 274} ∪
  {2m + 46 : 115 ≤ m ≤ 278}, and combined with
  ESC_ERA_LAW_268 for **every even R ≤ 602**.
- **Loop.v**: `ESC_ITER_602` / `ESC_ITER_602_step`
  discharge H_LOOP's ESC instances for
  270 ≤ R ≤ 602. **Fenced**: R ≥ 604 (m ≥ 279) —
  at the new frame ([110; 19; 0], 164) the rounds
  (count m − 115 ≤ 164) and the final grind
  (t = m − 115, floor t + 1 ≤ 164) both bind; the
  final grind at t = a2 would again be a DIPDESC
  descent whose dip at [110; 19; 0] fires hPX2A
  into a phase-7 continuation (the same proof
  pattern one level deeper; not a uniform
  induction — see the general-induction verdict in
  the Phase 38 summary at the top of this file).

### Grind8.v — the phase-7 merged unwind and the ESC-era law to R ≤ 1276 — Phase 40

The Phase 38 fence (m ≥ 279) mechanised by the same merged-unwind
pattern as Phases 37–38. Pre-verification: `rocq/hsim40.py` (the
hPX2A dispatch at the phase-7 dip shape, DIPDESC at [110; 19; 0],
GRIND108 stages A and B as primitive word walks at the real
parameters — 1,048,574 and 1,048,575 word rules — stage C at the
real frame ([19], 41) with a shrunk passenger, the whole parse at
two shrunk analogues (a2, g0) ∈ {(6, 36), (8, 48)} with
word/machine boundary agreement, and shrunk analogues of all
four finishes: ALL CHECKS PASS).

- **`GRIND108_MID` — PROVED**: the continuation grind at
  ([0], 18), g0 = 108, over an arbitrary carried rest:
  HC [0] 18 108 2 ((1, 1) :: (1, 2) :: (1, 2) :: (1, 2)^n ++ Rest)
  ⇢ HB [42; 19] (71 + n) 1 (7 + 2n) Rest. Stage A: PUSH/TDN/TUP,
  LOOPN 17 (floor-exact), DIPDESC 17, hPX2B0, POP ×18, TUP.
  Stage B (the boundary even grind at pb = [], g0 = 40 =
  2·18 + 4): PUSH/TDN/TUP, LOOPN 17 (floor-exact, (36, 2) → (2, 2)),
  PUSH/TDN/TUP, LOOPN 16 (floor-exact, (33, 2) → (1, 2)),
  DIPDESC 16, hPUSHX, POP ×17, hTUP2_1 onto ([19], 41), TDN, TUP.
  Stage C: LOOPN 31, PUSH/TDN/TUP, LOOPN 30, hGRIND 30, POP,
  hTRANS2_1, spine POP chain.
- **`PHASE7_TRANS19` / `PHASE7_TRANS42` — PROVED**: the
  transitional segments (TUP + hGRIND_even + hTUP2_1 + hTDN),
  residue-general (r ≥ 6), onto frames ([110; 19; 0], 164) and
  ([235; 42; 19], 334) respectively.
- **`PHASE7_TO_MID` — PROVED** (m ≥ 279): PHASE6_TO_MID +
  PHASE7_TRANS19 + 164 clean rounds (rounds_from4g, count
  exactly the frame) + final TUP + DIPDESC 164 + hPX2A +
  GRIND108_MID, landing at HB [42; 19] 235 1 335 over the
  passenger ((2m − 556, 2) :: Pe).
- **Endpoints — PROVED**: `ESC_TO_REGEN_604` (m = 279: TAIL;
  pb = [236; 42; 19], a = 335 + β); `ESC_TO_REGEN_606`
  (m = 280: TUP + hGRIND_even 165 + TAIL2; pb = [335; 235; 42; 19],
  a = β + 2); `ESC_TO_REGEN_608` (m = 281: PHASE7_TRANS42 + TAIL;
  a = 4 + β); `ESC_TO_REGEN_BIG7` (282 ≤ m ≤ 615: + rounds at
  ([235; 42; 19], 334), count m − 282, a final hGRIND (m − 282)
  and TAIL; a = 2m − 558 + β).
- **`ESC_ERA_LAW_40` / `ESC_ERA_LAW_1276` — PROVED**: via
  ESC_ERA_LAW_of, the ESC-era law β_next = 2β + 4 for
  R ∈ {604, 606, 608} ∪ {2m + 46 : 282 ≤ m ≤ 615}, and combined
  with ESC_ERA_LAW_602 for **every even R ≤ 1276**.
- **Loop.v**: `ESC_ITER_1276` / `ESC_ITER_1276_step` discharge
  H_LOOP's ESC instances for 604 ≤ R ≤ 1276. **Fenced**:
  R ≥ 1278 (m ≥ 616) — at the new frame ([235; 42; 19], 334)
  the rounds (count m − 282 ≤ 334) and the final grind
  (t = m − 282, floor t + 1 ≤ 334) both bind; the final grind
  at t = a2 would again be a DIPDESC descent whose dip at
  [235; 42; 19] fires hPX2A into a phase-8 continuation (the
  same finite-extension pattern one level deeper; Phase 38's
  general-induction verdict stands).

### Grind9.v — the phase-8 entry, stages A–C, and the cascade fence — Phase 41

- **Dev.v** (493 lines): `PX2Bgen` — the PX2B dispatch at a
  single-block prefix [b], b ≥ 5, a uniform family with the
  PX2A0 landing shape at cost b + 32 (chunk `PX2Bgen_chunk`,
  12 steps; `sweepF`; tail `PX2Bgen_tail`, 23 steps;
  b = b′′ + 5, cost b′′ + 37). The small blocks b = 2, 3, 4
  remain the accident chunks hPX2B2/3/4 (costs 28, 25, 22 in
  other shapes); b = 5, 6 agree with the family modulo the
  extra steps already packaged in hPX2B5/hPX2B6.
- **Grind.v** (461 lines): constructor `hPX2Bgen` + its
  `hstep_sound` case (cost b′′ + 37). `pred_cases` is
  unaffected (the new target is a B-section; the case falls
  by discrimination, as hPX2A0's did in Phase 36).
- **Grind9.v** (502 lines): `DIPDESC_even` (the even
  boundary descent at g0 = 2t + 4, general in t, pb, P, G);
  `PHASE8_TO_MID` (the phase-8 funnel, m ≥ 616);
  `PHASE8_STAGE_A` / `PHASE8_STAGE_B` / `PHASE8_STAGE_C`
  (the continuation's first three stages, each over an
  arbitrary carried rest); `PHASE8_TO_STAGE_D` (the
  composition — the mechanised phase-8 frontier at
  HC [5] 13 1 2 over (1, 2) :: (1, 1) :: R2, with R2 the
  explicit carried stack of the header narrative).
  **Fenced**: everything past that frontier — the
  continuation cascade consumes the whole passenger stack
  and leaves the section grammar (word walk stuck at a
  B-section over the empty stack; see the Phase 41
  narrative). No ESC-era-law extension, no new Loop.v
  discharge: the era law stays at R ≤ 1276. **(Phase 42
  corrects the reading of that fence — the terminal
  B-section over the empty stack IS the era-landing
  shape — and reduces the closure to the single
  statement CASCADE_LANDING; see the Grind10.v section
  below and the Phase 42 narrative at the top.)**

### Grind10.v — the cascade landing: correction, reduction, fenced core — Phase 42

- **`CASCADE_STAGE4` — PROVED**: the cascade's rounds
  stage in general: for m + 1 ≤ a,
  `hsteps (HC pb a 1 2 ((2m + 4, 2) :: P) 1)
  (HB pb a 1 (2m + 6) ((2, 2) :: P) 1)` — TDN + TUP +
  `hGRIND 0` + `GG_rounds` (Grind2.v). At the hsim41/42
  base analogue this is the stage
  HC [26; 25; 24; 5] 12 1 2 ((22, 2) :: …) →
  HB … 1 24 ((2, 2) :: …) (m = 9, floor 10 ≤ 12).
- **`CASCADE_POPFIN` — PROVED**: the cascade's final POP
  chain in era form: for 1 ≤ b,
  `hsteps (HB pb a 1 3 (repeat (1, 2) (b − 1)) 1)
  (HB pb (a + b − 1) 1 (2b + 1) [] 1)` — Grind6's
  `pop_chain_h_app` at s = 3. Every completed hsim42
  walk ends with a frame-growth step onto the rounds
  stage's source followed by this chain.
- **`CASCADE_LANDING` — the remaining core (a
  Definition, hypothesis-style)**: for every M ≥ 616
  and β ≥ 2, the stage-D source of
  `PHASE8_TO_STAGE_D` reaches `HB pb a 1 (2β + 1) [] 1`
  for some pb, a with β ≤ a. Stress-tested in
  `rocq/hsim42.py` (~50 shrunk-family landings, the
  odd-residue parity fence s = 2b + r2, machine REGEN
  at the terminal; growth probes CAP, never stuck).
  Its stages 1–3 have parameter-dependent parses
  (frame-growth count 2..6 across the sweep; the
  binding floor is inside the segment grinds), so a
  proof needs a totality theorem for the segment grind
  at g0 = 1 over an arbitrary deeper tail with
  existential frame/shuttle values — the grind
  analogue of `DIPDESC` for the g0 = 1 regime.
- **`ESC_TO_REGEN_BIG8_of` / `ESC_ERA_LAW_42` —
  PROVED modulo CASCADE_LANDING**: the phase-8 era
  law (β ↦ 2β + 4 at `esc_src (2M + 52) (β − 2)`) by
  `PHASE7_TO_MID` (all m ≥ 279 covers M ≥ 616) +
  `PHASE8_TO_STAGE_D` + the cascade + `ESC_ERA_LAW_of`
  (Grind3.v). Loop.v's `ESC_ITER_BIG8` /
  `ESC_ITER_BIG8_step` (Part 4c) discharge H_LOOP's
  ESC instances at every even R ≥ 1278 modulo the
  same parameter.

### Grind11.v — the cascade's stages 1–3, and the stage-4 core — Phase 43

- **`GG_odd` / `GG_rounds_odd` — PROVED**: the g0 = 1
  totality for odd residue pairs. `GG_rounds_odd` grinds
  `(2m + 1, 2)` to a `(1, 2)` head by induction on m over
  `Grind2.grind_round` (floor j0 + m + 1 ≤ a2);
  `GG_odd` = `grind_prefix` + `GG_rounds_odd`:
  `hsteps (HC pb a2 1 2 ((2*m + 3, 2) :: P) G)
  (HB pb a2 1 (2*m + 6) ((1, 2) :: P) G)` under the floor
  m + 1 ≤ a2, over an arbitrary frame pb and tail P.
  (Helper: `pop12`, POP chains over (1, 2)-spines.)
- **`CASCADE_STAGE1` — PROVED** (parity-free): TDN +
  POP (1, 2) + POP (1, 1) + `pop12` over the first
  spine + TUP + `hGRIND_even (n1 + 3)` + `hTUP2_1`:
  the stage-D stack at spine length n1 + 2 and residue
  r1 ≥ 5 reaches `HC [n1 + 17; 5] (2*n1 + 10) 1 2
  ((r1 − 4, 2) :: (1, 1) :: Tail)`.
- **`CASCADE_STAGE23` — PROVED**: the merged stages
  2+3 in the era (odd-r1) regime: `GG_odd` on
  (2*m1 + 3, 2) + POPs + `pop12` over the second spine
  + TUP on (r2, 2) + `hGRIND_even (m1 + n2 + 4)` +
  `hTUP2_1`, landing at the stage-4 source
  `HC (A1 + n2 + 4 :: x :: pb) (2*m1 + 2*n2 + 12) 1 2
  ((r2 − 4, 2) :: (1, 1) :: Tail)`, for r2 ≥ 6 under
  the single floor m1 + 1 ≤ A1 (both internal floors
  coincide; M-independent). Branches
  **`CASCADE_STAGE23_r2_4`** (r2 = 4: `hTRANS2_2`
  dispatch, landing on the POPFIN source at counter 3)
  and **`CASCADE_STAGE23_r2_2`** (r2 = 2: `hTRANS2_1`
  dispatch on the residue pair itself) — PROVED.
  All boundary formulas pre-verified in
  `rocq/hsim43.py` (ALL PHASE 43 CHECKS PASS: six
  generic odd-r1 points with every intermediate
  boundary asserted, both dispatch branches, two
  stage-4 boundary points, the M = 618 stage-4 branch).
- **`CASCADE_STAGE4_BIG` — the residual core (a
  Definition, hypothesis-style)**: for every M ≥ 1441
  and β ≥ 2, the stage-4 source
  `HC [428; 57; 5] 822 1 2 ((2*M − 1234, 2) :: (1, 1) ::
  repeat (1, 2) (β − 1)) 1` reaches
  `HB pb a 1 (2β + 1) [] 1` for some pb, a with β ≤ a.
  The boundary regime's mechanism (grind rounds hit
  j = a; DIPDESC / PX2A re-basings regenerate the
  budget) is documented in the file header and
  evidenced in hsim43; a proof needs a dip-aware
  totality for the rounds grind at this one frame.
- **`CASCADE_LANDING_of` — PROVED**:
  CASCADE_STAGE4_BIG → CASCADE_LANDING, by the
  five-way stage-4 dispatch (M = 616 / 617 branches,
  M = 618 degeneration, 619 ≤ M ≤ 1440 clean stage 4,
  M ≥ 1441 the core). **`ESC_ERA_LAW_43` — PROVED
  modulo CASCADE_STAGE4_BIG** (via ESC_ERA_LAW_42).
  Loop.v's `ESC_ITER_BIG8_43` / `ESC_ITER_BIG8_43_step`
  (Part 4d) discharge H_LOOP's ESC instances at every
  even R ≥ 1278 modulo CASCADE_STAGE4_BIG.

### Grind12.v — the stage-4 boundary grind, and the tail core — Phase 44

- **`GG_boundary` — PROVED** (the phase's core totality):
  the boundary grind of the pair (2m + 4, 2) at counter
  a ≤ m, frame- and rest-general:
  `hsteps (HC pb a 1 2 ((2*m + 4, 2) :: w) G)
  (HC pb 0 3 2 (repeat (1, 2) a ++ ((2*(m − a) + 2, 2) :: w)) G)`.
  Proof: TDN + TUP + `hGRIND` 0 + **`GG_rounds_part`**
  (a − 1 clean rounds; GG_rounds with the endpoint left
  symbolic) + TUP + `DIPDESC` a — the last round
  dispatches through the dip exactly when the counter
  budget j = a is exhausted. This is the dip-aware
  rounds totality the Phase 43 core statement called
  for.
- **`STAGE4_SEG1` / `STAGE4_SEG2` — PROVED**: SEG1 =
  GG_boundary at [f; p; 5] + `hPX2A`, landing at
  `HC [5] (p − 1) (f − 2) 2 (S1s a m b)`; SEG2 = `hPUSH`
  + GG_boundary at [5] (counter p − 2, pair
  (2·mp + 4, 2)) + `hPX2B5`, landing at
  `HB [0] 4 1 4 (S2s mp p a m b)`.
- **`STAGE4_T1` / `STAGE4_T2` — PROVED**: T1 = POP (1, 1)
  + `pop12` p + `hTUP` + `hGRIND_even` p, landing at
  `HB [0] (p + 4) 1 (2p + 4) ((2, 2) :: (g2 − 2, 2) :: S1s)`
  with g2 = 2(mp − p + 2) + 2; T2 = one `hTUP2_1` step
  onto [p + 5; 0], the pair becoming (2·m3 + 4, 2),
  m3 = mp − p − 1 (domain p ≥ 2, mp ≥ p + 1).
- **`STAGE4_T3` — PROVED** (era regime 2p + 4 ≤ m3):
  GG_boundary at counter 2p + 4 + `hPX2A0`, landing at
  `HB [0] 3 1 2 ((p + 1, 2) :: R3s p m3 a m b)`.
- **`STAGE4_T4` — PROVED** (p = 2q + 1, q ≥ 5): `hTUP` +
  `grind_prefix` + `GG_rounds_part` 2 + `hTUP` +
  `DIPDESC` 3 + `hPX2B0`, landing at
  `HB [] 0 1 5 (S4s q m3 a m b)` — the bottom frame.
- **`CASCADE_STAGE4_TAIL` (Definition)**: the residual
  core — the tail traversal
  `HB [] 0 1 5 (TAILs q v3 vM a b) 1` →
  `HB pb A 1 (2b + 1) [] 1` with b ≤ A, for q ≥ 5,
  b ≥ 2. Strictly smaller than CASCADE_STAGE4_BIG:
  bottom frame, era parities baked in, parameters the
  tail's own.
- **`CASCADE_STAGE4_BIG_of` — PROVED**:
  CASCADE_STAGE4_BIG modulo CASCADE_STAGE4_TAIL (the
  composition SEG1 + SEG2 + T1 + T2 + T3 + T4 at the era
  point, closed by `S4s_era`).
- **`ESC_ERA_LAW_44` — PROVED**: the phase-8 era law
  (β ↦ 2β + 4 at every even R ≥ 1278) modulo
  CASCADE_STAGE4_TAIL, via ESC_ERA_LAW_43 ∘
  CASCADE_STAGE4_BIG_of.
- Evidence: `rocq/hsim44.py` (ALL PHASE 44 CHECKS PASS —
  segment boundaries asserted verbatim at nine stage-4
  points, five T4-source points, one growth probe; all
  walks over proved constructors only, all landings the
  era shape).

### Grind13.v — the stage-4 tail at the era slice, and the TAIL2_BIG core — Phase 45

- **`TAIL_LAYER0` / `TAIL_LAYER1` — PROVED**: the tail's
  layers 0–1 at the era slice (q, v3, a) = (28, 34, 822)
  — the only instantiation of CASCADE_STAGE4_TAIL the
  development uses — symbolic in (v3, vM, a, β) resp.
  (vM, β), landing on the layer-2 residue state
  `HB [243; 135; 35; 20; 0] 893 1 1651
  ((2·vM + 2, 2) :: (1, 1) :: (1, 2)^(β − 1))`.
- **`TAIL2_CLEAN` — PROVED**: the layer-2 residue in the
  clean range vM ≤ 1652 (four dispatches; final counters
  β + 1651 / β + 2 / β + 4 / 2·vM + β).
- **`TAIL2_BIG` (Definition)**: the residual core after
  Phase 45 — the layer-2 residue totality at the residue
  state, vM ≥ 1653 only (the boundary regime).
- **`TAIL_ERA_of` / `CASCADE_STAGE4_BIG_45` /
  `ESC_ERA_LAW_45` — PROVED**: the era law at every even
  R ≥ 1278 modulo TAIL2_BIG.
- Evidence: `rocq/hsim45.py` (ALL PHASE 45 CHECKS PASS).

### Grind14.v — the TAIL2_BIG descent, and the TAIL2_END core — Phase 46

- **`DIPGRIND` — PROVED** (the phase's core totality):
  the boundary rounds at a general counter,
  `hsteps (HC pb A 3 2 ((2 * A + r, 2) :: w) G)
  (HC pb 0 3 2 (repeat (1, 2) A ++ ((r, 2) :: w)) G)`
  for 1 ≤ A, 1 ≤ r. Proof: `hGRIND` 0 +
  `GG_rounds_part` (A − 1) + TUP + `DIPDESC` A.
- **`CLEANG_odd` / `CLEANG_even` — PROVED**: the clean
  grinds at counter 3 of an odd pair (2m + 3, 2)
  (floor m + 2 ≤ a2; closes at (1, 2), shuttle 2m + 8)
  and of an even pair (2m + 2, 2) (floor m + 1 ≤ a2;
  closes at (2, 2), shuttle 2m + 6).
- **`TAIL2_FRONT` — PROVED**: the TAIL2_BIG source
  reaches the PX2A landing `px(k, β)`,
  k = vM − 1652 (TUP + `hGRIND_even` 823 + TUP2_1 +
  `GG_boundary` (1650, vM − 3) + PX2A).
- **`DESCENT46` — PROVED**: the descent from
  `px(k, β)` to the END state
  `HB [317; 40; 14; 5] 2204 1 3711
  ((2k, 2) :: (1, 1) :: (1, 2)^(β − 1))` as one hsteps
  chain, uniform in (k, β) with no side conditions:
  DIPGRIND at (241, 405), (33, 63), (3, 6), (3, 2);
  PX2A / PX2A0 / PX2B0 / PUSHX dip exits; regrowth to
  [317; 40; 14; 5]; CLEANG_odd at the (57, 2) and
  (399, 2) pairs.
- **`END46_1` / `END46_2` / `END46_3` / `END46_big` —
  PROVED**: the END state closes for k = 1 (A =
  3711 + β), k = 2 (A = β + 2), k = 3 (A = β + 4) and
  4 ≤ k ≤ 3713 (A = 2k + β − 2; the last segment is
  CLEANG_even at counter 3710, floor 2k − 6 ≤ 2·3710).
- **`TAIL2_END` (Definition)**: the residual core —
  the END totality for k ≥ 3714 alone.
- **`TAIL2_BIG_of` — PROVED**: Grind13's TAIL2_BIG
  modulo TAIL2_END; the k ≤ 3713 range is discharged
  outright, so TAIL2_BIG is proved for
  1653 ≤ vM ≤ 5365.
- **`ESC_ERA_LAW_46` — PROVED**: the phase-8 era law
  (β ↦ 2β + 4 at every even R ≥ 1278) modulo
  TAIL2_END, via ESC_ERA_LAW_45 ∘ TAIL2_BIG_of.
- Evidence: `rocq/hsim46.py` (ALL PHASE 46 CHECKS
  PASS — 51 descent waypoints asserted verbatim at
  six k-values × β ∈ {2, 3}; END parses/finals for
  k ≤ 3713; full source walks for vM ≤ 5365; the
  k ≥ 3714 fence finals at k = 3714 / 5000).

### Grind15.v — the END re-descent, and the TAIL2_END2 core — Phase 47

- **`END47_FRONT` — PROVED**: the END front (TUP +
  `hGRIND_even` 1853 + TUP2_1 + TDN + TUP) lands on
  the DIPGRIND source
  `HC [2204; 317; 40; 14; 5] 3710 3 2
  ((2k − 6, 2) :: (1, 1) :: (1, 2)^(β − 1))`
  for k ≥ 4.
- **`CASCADE47` — PROVED**: the first re-descent
  cascade as a fixed parse of 34 segments over an
  **arbitrary carried tail w** (the stack is never
  inspected): ten DIPGRIND levels at (315, 1568),
  (12, 10), (636, 290), (31, 258), (3, 5), (3, 2),
  (72, 108), (3, 36), (3, 2), (13, 4), landing at
  `HB [1279; 745; 151; 77; 35; 20; 0] 289 1 3
  ((1, 2)^3712 ++ w)`. The re-descent is NOT a
  return to the END state — no END-shaped
  configuration recurs.
- **`END47_TO_TOP` — PROVED**: END → front →
  DIPGRIND (3710, ρ), ρ = 2(k − 3713) → CASCADE47 →
  `pop12` 3712 → the TOP state
  `HB [1279; 745; 151; 77; 35; 20; 0] 4001 1 7427
  ((ρ, 2) :: (1, 1) :: (1, 2)^(β − 1))`,
  uniform for every k ≥ 3714.
- **`TOP47_2` / `TOP47_4` / `TOP47_6` — PROVED**:
  TOP closes at ρ = 2 (TRANS2_1 + CASCADE_POPFIN,
  A = 7427 + β), ρ = 4 (TUP + `hGRIND_even` 3711 +
  TRANS2_2 + CASCADE_POPFIN, A = β + 2) and ρ = 6
  (TUP + `hGRIND_even` 3711 + TUP2_1 + TDN +
  TRANS2_1 + CASCADE_POPFIN, A = β + 4).
- **`TOP47_BAND` — PROVED**: TOP closes in band 1,
  ρ = 2j with 4 ≤ j ≤ 7429 (8 ≤ ρ ≤ 14858): the
  pair (ρ − 6, 2) at counter 7426 grinds cleanly by
  `CLEANG_even` (floor exactly ρ ≤ 14858), then
  TRANS2_1 + CASCADE_POPFIN, A = ρ + β − 2.
- **`TAIL2_END2` (Definition)**: the residual core
  — the TOP-state totality for ρ = 2j, j ≥ 7430
  (ρ ≥ 14860, i.e. k ≥ 11143), where the GRIND2
  pair takes the DIPDESC boundary a second time
  and descends through a new cascade with
  different constants.
- **`TAIL2_END_of47` — PROVED**: Grind14's
  TAIL2_END modulo TAIL2_END2; the whole first
  k-band 3714 ≤ k ≤ 11142 is discharged outright.
- **`ESC_ERA_LAW_47` — PROVED**: the phase-8 era
  law (β ↦ 2β + 4 at every even R ≥ 1278) modulo
  TAIL2_END2, via ESC_ERA_LAW_46 ∘ TAIL2_END_of47.
- Evidence: `rocq/hsim47.py` (ALL PHASE 47 CHECKS
  PASS — the 37-waypoint chain asserted verbatim at
  eight (k, β) points; band finals; the cycle-2
  fence at k = 11143 / 12000 / 20000).

### Grind16.v — the TOP second descent, and the TAIL2_END3 core — Phase 48

- **`CASCADE48` — PROVED**: the second re-descent
  cascade as a fixed parse of 24 segments over an
  **arbitrary carried tail w** (the stack is never
  inspected): five DIPGRIND levels at (1277, 1441),
  (149, 441), (33, 5), (3, 6), (3, 2), the
  bottom-frame excursion (PX2B0, PUSHX), and the
  regrowth with `CLEANG_odd` at the pairs (435, 2)
  and (1435, 2), landing at
  `HB [1589; 225; 40; 14; 5] 10430 1 16299 w`
  from the DIP2 spine
  `HC [4001; 1279; 745; 151; 77; 35; 20; 0] 0 3 2
  ((1, 2)^7426 ++ w)`.
- **`TOP48_TO_TOP2` — PROVED**: TOP → front (the
  first five steps of `TOP47_BAND`) → GRIND2 →
  DIPGRIND (7426, 2(j − 7429)) → CASCADE48 → the
  TOP2 state
  `HB [1589; 225; 40; 14; 5] 10430 1 16299
  ((2(j − 7429), 2) :: (1, 1) :: (1, 2)^(β − 1))`,
  uniform for every j ≥ 7430.
- **`TOP48_2` / `TOP48_4` / `TOP48_6` — PROVED**:
  TOP2 closes at r = 2 (TRANS2_1 + CASCADE_POPFIN,
  A = 16299 + β), r = 4 (TUP + `hGRIND_even` 8147 +
  TRANS2_2 + CASCADE_POPFIN, A = β + 2) and r = 6
  (TUP + `hGRIND_even` 8147 + TUP2_1 + TDN +
  TRANS2_1 + CASCADE_POPFIN, A = β + 4).
- **`TOP48_BAND` — PROVED**: TOP2 closes in band 2,
  r = 2j₂ with 4 ≤ j₂ ≤ 16301 (8 ≤ r ≤ 32602): the
  pair (r − 6, 2) at counter 16298 grinds cleanly by
  `CLEANG_even` (floor exactly r ≤ 32602 — the
  counter is the shuttle 16298 moved into the
  counter slot by TUP2_1, not the frame head 10430;
  the harness refuted the first draft's 10430),
  then TRANS2_1 + CASCADE_POPFIN, A = r + β − 2.
- **`TAIL2_END3` (Definition)**: the residual core
  — the TOP2-state totality for r = 2j, j ≥ 16302
  (r ≥ 32604, i.e. TOP parameter j ≥ 23731), where
  the GRIND3 pair takes the DIPDESC boundary a
  third time and descends through a third cascade
  with different constants.
- **`TAIL2_END2_of48` — PROVED**: Grind15's
  TAIL2_END2 modulo TAIL2_END3; the whole range
  7430 ≤ j ≤ 23730 is discharged outright.
- **`ESC_ERA_LAW_48` — PROVED**: the phase-8 era
  law (β ↦ 2β + 4 at every even R ≥ 1278) modulo
  TAIL2_END3, via ESC_ERA_LAW_47 ∘ TAIL2_END2_of48.
- Evidence: `rocq/hsim48.py` (ALL PHASE 48 CHECKS
  PASS — the 26-waypoint chain asserted verbatim at
  six (j, β) points incl. a junk-tail probe; TOP2
  band finals at eight points; the third fence at
  j = 23731 / 24000 / 30000).

### Grind17.v — the TOP2 third descent, and the TAIL2_END4 core — Phase 49

- **`CASCADE49` — PROVED**: the third re-descent
  cascade as a fixed parse of 47 segments over an
  **arbitrary carried tail w** (the stack is never
  inspected): fourteen DIPGRIND levels at
  (1587, 7250), (38, 143), (3, 2), (3322, 600),
  (52, 1563), (112, 1333), (3, 45), (13, 13),
  (242, 843), (18, 108), (43, 16), (3, 6), (18, 2),
  (3, 2), eight fronts (TUP + `hGRIND_even` t +
  TUP2_1 + TDN + TUP) at pairs 143, 7250, 1563, 13,
  1333, 16, 843, 600, three PX2Bgen dips, three
  bottom-frame excursions (PX2B0, PUSHX), and the
  `CLEANG_odd` levels 67, 2, 417 and `CLEANG_even`
  levels 4, 296, landing at
  `HB [7493; 3816; 259; 93; 50; 14; 5] 16899 1
  32603 w`
  from the DIP3 spine
  `HC [10430; 1589; 225; 40; 14; 5] 0 3 2
  ((1, 2)^16298 ++ w)`.
- **`TOP49_TO_TOP3` — PROVED**: TOP2 → front (the
  `TOP48_BAND` front shape) → GRIND3 →
  DIPGRIND (16298, 2(j − 16301)) → CASCADE49 → the
  TOP3 state
  `HB [7493; 3816; 259; 93; 50; 14; 5] 16899 1
  32603 ((2(j − 16301), 2) :: (1, 1) ::
  (1, 2)^(β − 1))`,
  uniform for every j ≥ 16302.
- **`TOP49_2` / `TOP49_4` / `TOP49_6` — PROVED**:
  TOP3 closes at r3 = 2 (TRANS2_1 + CASCADE_POPFIN,
  A = 32603 + β), r3 = 4 (TUP + `hGRIND_even` 16299 +
  TRANS2_2 + CASCADE_POPFIN, A = β + 2) and r3 = 6
  (TUP + `hGRIND_even` 16299 + TUP2_1 + TDN +
  TRANS2_1 + CASCADE_POPFIN, A = β + 4).
- **`TOP49_BAND` — PROVED**: TOP3 closes in band 3,
  r3 = 2j₃ with 4 ≤ j₃ ≤ 32605 (8 ≤ r3 ≤ 65210): the
  pair (r3 − 6, 2) at counter 32602 grinds cleanly by
  `CLEANG_even` (floor exactly r3 ≤ 65210 — the
  counter is the shuttle 32602 moved into the
  counter slot by TUP2_1, not the frame head 16899),
  then TRANS2_1 + CASCADE_POPFIN, A = r3 + β − 2.
- **`TAIL2_END4` (Definition)**: the residual core
  — the TOP3-state totality for r3 = 2j, j ≥ 32606
  (r3 ≥ 65212, i.e. TOP2 parameter j ≥ 48907), where
  the GRIND4 pair takes the DIPDESC boundary a
  fourth time and descends through a fourth cascade
  with different constants.
- **`TAIL2_END3_of49` — PROVED**: Grind16's
  TAIL2_END3 modulo TAIL2_END4; the whole range
  16302 ≤ j ≤ 48906 is discharged outright.
- **`ESC_ERA_LAW_49` — PROVED**: the phase-8 era
  law (β ↦ 2β + 4 at every even R ≥ 1278) modulo
  TAIL2_END4, via ESC_ERA_LAW_48 ∘ TAIL2_END3_of49.
- Evidence: `rocq/hsim49.py` (ALL PHASE 49 CHECKS
  PASS — the 49-waypoint chain asserted verbatim at
  five (j, β) points incl. a junk-tail probe; TOP3
  band finals at eight points; the fourth fence at
  j = 48907 / 49000 / 60000; the walker is a
  streaming variant of the hsim45 recorder — the
  recording walker was OOM-killed on the ~50k-pair
  stacks of this descent).

### Grind18.v — the TOP3 fourth descent, and the TAIL2_END5 core — Phase 50

- **`CASCADE50` — PROVED**: the fourth re-descent
  cascade as a fixed parse of 64 segments over an
  **arbitrary carried tail w** (the stack is never
  inspected): eleven DIPGRIND levels at
  (7491, 1911), (257, 3296), (612, 2066), (12, 279),
  (32, 209), (3, 5), (3, 2), (74, 55), (3, 37),
  (3, 2), (13, 5), six full fronts (TUP +
  `hGRIND_even` t + TUP2_1 + TDN + TUP) at pairs
  3296, 279, 209, 55, 2066, 1911 and one partial
  front at pair 5, three PX2A + PUSH + TDN + TUP
  descents, two PX2Bgen dips, one PX2B0, three
  PUSHX bottom excursions, and the `CLEANG_odd`
  levels 23, 951 and `CLEANG_even` level 1029,
  landing at
  `HB [9558; 1285; 774; 112; 20; 0] 47594 1
  67121 w`
  from the DIP4 spine
  `HC [16899; 7493; 3816; 259; 93; 50; 14; 5]
  0 3 2 ((1, 2)^32602 ++ w)`.
- **`TOP50_TO_TOP4` — PROVED**: TOP3 → front (the
  `TOP49_BAND` front shape) → GRIND4 →
  DIPGRIND (32602, 2(j − 32605)) → CASCADE50 → the
  TOP4 state
  `HB [9558; 1285; 774; 112; 20; 0] 47594 1
  67121 ((2(j − 32605), 2) :: (1, 1) ::
  (1, 2)^(β − 1))`,
  uniform for every j ≥ 32606.
- **`TOP50_2` / `TOP50_4` / `TOP50_6` — PROVED**:
  TOP4 closes at r4 = 2 (TRANS2_1 + CASCADE_POPFIN,
  A = 67121 + β), r4 = 4 (TUP + `hGRIND_even` 33558 +
  TRANS2_2 + CASCADE_POPFIN, A = β + 2) and r4 = 6
  (TUP + `hGRIND_even` 33558 + TUP2_1 + TDN +
  TRANS2_1 + CASCADE_POPFIN, A = β + 4).
- **`TOP50_BAND` — PROVED**: TOP4 closes in band 4,
  r4 = 2j₄ with 4 ≤ j₄ ≤ 67123 (8 ≤ r4 ≤ 134246): the
  pair (r4 − 6, 2) at counter 67120 grinds cleanly by
  `CLEANG_even` (floor exactly r4 ≤ 134246 — the
  counter is the shuttle 67121 moved into the
  counter slot by TUP2_1, not the frame head 47594),
  then TRANS2_1 + CASCADE_POPFIN, A = r4 + β − 2.
- **`TAIL2_END5` (Definition)**: the residual core
  — the TOP4-state totality for r4 = 2j, j ≥ 67124
  (r4 ≥ 134248, i.e. TOP3 parameter j ≥ 99729), where
  the GRIND5 pair takes the DIPDESC boundary a
  fifth time and descends through a fifth cascade
  with different constants.
- **`TAIL2_END4_of50` — PROVED**: Grind17's
  TAIL2_END4 modulo TAIL2_END5; the whole range
  32606 ≤ j ≤ 99728 is discharged outright.
- **`ESC_ERA_LAW_50` — PROVED**: the phase-8 era
  law (β ↦ 2β + 4 at every even R ≥ 1278) modulo
  TAIL2_END5, via ESC_ERA_LAW_49 ∘ TAIL2_END4_of50.
- Evidence: `rocq/hsim50.py` (ALL PHASE 50 CHECKS
  PASS — the 82-waypoint chain asserted verbatim at
  five (j, β) points incl. a junk-tail probe; TOP4
  band finals at nine points; the fifth fence at
  j = 99729 / 99800 / 120000; the walker is the
  streaming variant of the hsim45 recorder).

### Grind19.v — the TOP4 fifth descent, and the TAIL2_END6 core — Phase 51

- **`CASCADE51` — PROVED**: the fifth re-descent
  cascade as a fixed parse of 12 segments over an
  **arbitrary carried tail w** (the stack is never
  inspected): PX2A + PUSH + TDN + TUP onto
  [1285; 774; 112; 20; 0] (pair 47588), the
  DIPGRIND level (9556, 28476), PX2A onto
  [112; 20; 0], `hGRIND` 640, POP, pop12 9558,
  TUP + `hGRIND_even` 10199 onto the front of pair
  28474, TUP2_1 + TDN + TUP onto
  [10332; 112; 20; 0] (pair 28470), `CLEANG_even`
  14234, TRANS2_1 and pop12 67122, landing at
  `HB [20403; 10332; 112; 20; 0] 95597 1
  134247 w`
  from the DIP5 spine
  `HC [47594; 9558; 1285; 774; 112; 20; 0]
  0 3 2 ((1, 2)^67120 ++ w)`. (Shorter than
  CASCADE50's 64 segments: the TOP4 frame's blocks
  align so that two DIPGRIND levels and one clean
  grind suffice.)
- **`TOP51_TO_TOP5` — PROVED**: TOP4 → front →
  GRIND5 → DIPGRIND (67120, 2(j − 67123)) →
  CASCADE51 → the TOP5 state
  `HB [20403; 10332; 112; 20; 0] 95597 1
  134247 ((2(j − 67123), 2) :: (1, 1) ::
  (1, 2)^(β − 1))`,
  uniform for every j ≥ 67124.
- **`TOP51_2` / `TOP51_4` / `TOP51_6` — PROVED**:
  TOP5 closes at r5 = 2 (TRANS2_1 + CASCADE_POPFIN,
  A = 134247 + β), r5 = 4 (TUP + `hGRIND_even` 67121 +
  TRANS2_2 + CASCADE_POPFIN, A = β + 2) and r5 = 6
  (TUP + `hGRIND_even` 67121 + TUP2_1 + TDN +
  TRANS2_1 + CASCADE_POPFIN, A = β + 4).
- **`TOP51_BAND` — PROVED**: TOP5 closes in band 5,
  r5 = 2j₅ with 4 ≤ j₅ ≤ 134249 (8 ≤ r5 ≤ 268498): the
  pair (r5 − 6, 2) at counter 134246 grinds cleanly by
  `CLEANG_even` (floor exactly r5 ≤ 268498 — the
  counter is the shuttle 134247 moved into the
  counter slot by TUP2_1, not the frame head 95597),
  then TRANS2_1 + CASCADE_POPFIN, A = r5 + β − 2.
- **`TAIL2_END6` (Definition)**: the residual core
  — the TOP5-state totality for r5 = 2j, j ≥ 134250
  (r5 ≥ 268500, i.e. TOP4 parameter j ≥ 201373), where
  the GRIND6 pair takes the DIPDESC boundary a
  sixth time and descends through a sixth cascade
  with different constants.
- **`TAIL2_END5_of51` — PROVED**: Grind18's
  TAIL2_END5 modulo TAIL2_END6; the whole range
  67124 ≤ j ≤ 201372 is discharged outright.
- **`ESC_ERA_LAW_51` — PROVED**: the phase-8 era
  law (β ↦ 2β + 4 at every even R ≥ 1278) modulo
  TAIL2_END6, via ESC_ERA_LAW_50 ∘ TAIL2_END5_of51.
- Evidence: `rocq/hsim51.py` (ALL PHASE 51 CHECKS
  PASS — the 16-waypoint chain asserted verbatim at
  five (j, β) points incl. a junk-tail probe; TOP5
  finals asserted verbatim; the sixth fence at
  j = 201373 / 201374 / 210000; the walker is the
  streaming variant of the hsim45 recorder).

### Grind20.v — the TOP5 sixth descent, and the TAIL2_END7 core — Phase 52

- **`CASCADE52` — PROVED** (as the composition
  `CASCADE52a` ∘ `CASCADE52b` ∘ `CASCADE52c` ∘
  `CASCADE52d`): the sixth re-descent cascade as a
  fixed parse of 227 steps over an **arbitrary
  carried tail w** (the stack is never inspected):
  52 TUP, 33 TDN, 30 pop12, 22 DIPGRIND levels at
  (20401, 54789), (110, 10106), (3, 6), (3, 2),
  (226, 9648), (12, 87), (32, 17), (3, 5), (3, 2),
  (474, 8694), (47, 204), (954, 6780), (101, 471),
  (3, 40), (3, 2), (13, 8), (208, 49), (33, 38),
  (3, 6), (3, 2), (1962, 2850), (245, 884),
  18 TUP2_1, 14 `hGRIND_even`, 11 PUSH, 8 POP,
  7 TRANS2_1, the `CLEANG_even` levels 98, 15, 438,
  1421, the `CLEANG_odd` levels 4, 20 and the final
  `CLEANG_odd` 27390 (consuming the (20401, 54789)
  residue that rides near the stack bottom through
  the whole parse), and four PX2B0 + PUSHX bottom
  excursions through the empty frame, landing at
  `HB [23252; 3931; 2847; 569; 287; 14; 5] 175058 1
  323287 w`
  from the DIP6 spine
  `HC [95597; 20403; 10332; 112; 20; 0]
  0 3 2 ((1, 2)^134246 ++ w)`. (The four-way split,
  and the eqb/vm numeral rewrites in `CASCADE52d`,
  `TOP52_4`, `TOP52_6`, `TOP52_BAND` and
  `TAIL2_END6_of52`, are a compile-time fix-up for
  conversion stack overflows — see the Phase 52
  narrative's fix-up note. No statement changed.)
- **`TOP52_TO_TOP6` — PROVED**: TOP5 → front →
  GRIND6 → DIPGRIND (134246, 2(j − 134249)) →
  CASCADE52 → the TOP6 state
  `HB [23252; 3931; 2847; 569; 287; 14; 5] 175058 1
  323287 ((2(j − 134249), 2) :: (1, 1) ::
  (1, 2)^(β − 1))`,
  uniform for every j ≥ 134250.
- **`TOP52_2` / `TOP52_4` / `TOP52_6` — PROVED**:
  TOP6 closes at r6 = 2 (TRANS2_1 + CASCADE_POPFIN,
  A = 323287 + β), r6 = 4 (TUP + `hGRIND_even` 161641 +
  TRANS2_2 + CASCADE_POPFIN, A = β + 2) and r6 = 6
  (TUP + `hGRIND_even` 161641 + TUP2_1 + TDN +
  TRANS2_1 + CASCADE_POPFIN, A = β + 4).
- **`TOP52_BAND` — PROVED**: TOP6 closes in band 6,
  r6 = 2j₆ with 4 ≤ j₆ ≤ 323289 (8 ≤ r6 ≤ 646578): the
  pair (r6 − 6, 2) at counter 323286 grinds cleanly by
  `CLEANG_even` (floor exactly r6 ≤ 646578 — the
  counter is the shuttle 323287 moved into the
  counter slot by TUP2_1, not the frame head 175058),
  then TRANS2_1 + CASCADE_POPFIN, A = r6 + β − 2.
- **`TAIL2_END7` (Definition)**: the residual core
  — the TOP6-state totality for r6 = 2j, j ≥ 323290
  (r6 ≥ 646580, i.e. TOP5 parameter j ≥ 457539), where
  the GRIND7 pair takes the DIPDESC boundary a
  seventh time and descends through a seventh cascade
  with different constants.
- **`TAIL2_END6_of52` — PROVED**: Grind19's
  TAIL2_END6 modulo TAIL2_END7; the whole range
  134250 ≤ j ≤ 457538 is discharged outright.
- **`ESC_ERA_LAW_52` — PROVED**: the phase-8 era
  law (β ↦ 2β + 4 at every even R ≥ 1278) modulo
  TAIL2_END7, via ESC_ERA_LAW_51 ∘ TAIL2_END6_of52.
- Evidence: `rocq/hsim52.py` (ALL PHASE 52 CHECKS
  PASS — the 232-waypoint chain asserted verbatim at
  five (j, β) points incl. a junk-tail probe; TOP6
  finals asserted verbatim; the seventh fence at
  j = 457539 / 457540 / 500000; the full (134250, 2)
  walk replayed through the walker's macro/prim
  functions and classified into 229 lemma
  applications with 0 unclassified runs; the walker
  is the streaming variant of the hsim45 recorder).

### Grind21.v — the TOP6 seventh descent, and the TAIL2_END8 core — Phase 53

- **`CASCADE53` — PROVED** (as the composition
  `CASCADE53a` ∘ `CASCADE53b` ∘ `CASCADE53c` ∘
  `CASCADE53d` ∘ `CASCADE53e` ∘ `CASCADE53f` ∘
  `CASCADE53g`): the seventh re-descent cascade as
  a fixed parse of 337 steps over an **arbitrary
  carried tail w** (the stack is never inspected):
  74 TUP, 49 TDN, 49 pop12, 34 DIPGRIND levels at
  (23250, 128552), (50436, 27674), (567, 24959),
  (12, 257), (32, 187), (3, 5), (3, 2), (74, 33),
  (3, 37), (3, 2), (13, 5), (1172, 22609),
  (110, 503), (3, 6), (3, 2), (226, 45), (12, 87),
  (32, 17), (3, 5), (3, 2), (2394, 17815),
  (302, 1040), (3, 37), (3, 2), (13, 5),
  (4794, 8221), (613, 2203), (18, 298), (18, 2),
  (43, 206), (3, 6), (3, 2), (92, 16), (12, 20),
  27 TUP2_1, 20 `hGRIND_even`, 18 PUSH, 15 POP,
  12 PX2A, 9 PUSHX, 6 PX2Bgen, 6 TRANS2_1, 5 PX2B0,
  5 `CLEANG_odd` at levels 12 / 4 / 18 / 1097 /
  4106, 4 `CLEANG_even` at levels 516 / 6 / 4 /
  13833, 3 PX2A0 and 1 `hGRIND` at level 1963; it
  descends through the empty frame (PX2B0 + PUSHX
  bottom excursions) and regrows a nine-block
  frame, ending in the TOP7 state below. The
  (50436, 27674) residual rides near the stack
  bottom through the whole parse and is consumed
  by the last `CLEANG_odd` 4106; the other clean
  exits are `CLEANG_even` 516 / 6 / 4 / 13833 and
  `CLEANG_odd` 12 / 4 / 18 / 1097.
- **`TOP53_TO_TOP7` — PROVED**: the TOP6 front
  (TUP + `hGRIND_even` 161641 + TUP2_1 + TDN +
  TUP), then GRIND7 (the DIPGRIND rounds at
  counter 323286 with the pair (2(j − 323289), 2)),
  landing by **DIPGRIND (323286, 2(j − 323289))**
  on the DIP7 spine `HC [175058; 23252; 3931;
  2847; 569; 287; 14; 5] 0 3 2 ((1, 2)^323286 ++
  W)`, then `CASCADE53` — reaching the **TOP7
  state** `HB [109099; 62236; 6030; 630; 191; 113;
  33; 19; 0] 350961 1 646579 W`, W = ((2(j −
  323289), 2) :: (1, 1) :: (1, 2)^(β − 1)), for
  every j ≥ 323290 and β ≥ 2. Not a return to
  TOP6 or TOP5: the frame grew to nine blocks.
- **`TOP53_2` / `TOP53_4` / `TOP53_6` /
  `TOP53_BAND` — PROVED**: the TOP7 state closed
  by the residual pair's size r7 = 2(j − 323289):
  r7 = 2 by TRANS2_1 + `CASCADE_POPFIN`
  (A = 646579 + β); r7 = 4 by TUP + `hGRIND_even`
  323287 + TRANS2_2 + `CASCADE_POPFIN` (A = β + 2);
  r7 = 6 by TUP + `hGRIND_even` 323287 + TUP2_1 +
  TDN + TRANS2_1 + `CASCADE_POPFIN` (A = β + 4);
  and throughout band 7, 8 ≤ r7 ≤ 1293162
  (r7 = 2j₇, 4 ≤ j₇ ≤ 646581), by TUP +
  `hGRIND_even` 323287 + TUP2_1 + TDN + TUP onto
  `HC [350961; 109099; 62236; 6030; 630; 191; 113;
  33; 19; 0] 646578 3 2 ((r7 − 6, 2) :: tail)`,
  whose pair grinds **cleanly** by `CLEANG_even`
  (the floor (r7 − 8)/2 + 1 ≤ 646578 is exactly
  r7 ≤ 1293162 — the counter is the 646578 the
  TUP2_1 moved the shuttle into, not the frame
  head 350961), then TRANS2_1 + `CASCADE_POPFIN`
  (A = r7 + β − 2).
- **`TAIL2_END8`** (a Definition, a lemma
  parameter — not an axiom): the TOP7 totality at
  r7 = 2j, **j ≥ 646582 only** — the strictly
  smaller core this phase reduces to. Beyond band
  7 (r7 ≥ 1293164, i.e. TOP6-parameter j ≥ 969871)
  the pair (r7 − 6, 2) at counter 646578 exceeds
  the CLEANG_even floor and the rounds take the
  DIPDESC boundary an eighth time; hsim53.py
  Part 3 asserts the GRIND8 state and the
  DIPGRIND (646578, r7 − 1293162) landing at
  j = 969871 / 969872 / 1000000.
- **`TAIL2_END7_of53` — PROVED modulo
  TAIL2_END8**: `TAIL2_END7 → TAIL2_END7`'s band
  part proved, the rest reduced — precisely,
  TAIL2_END7 holds for 323290 ≤ j ≤ 969870
  unconditionally, and for j ≥ 969871 assuming
  TAIL2_END8. **`ESC_ERA_LAW_53` — PROVED modulo
  TAIL2_END8**: the ESC era law for every even
  R ≥ 1278.
- **Conversion fix-ups (Phase 53)**: CASCADE53 was
  split into seven sub-lemmas from the start (the
  Phase 52 lesson), yet two further overflow
  classes appeared at this scale. (1) The inline
  `replace … by (Nat.eqb_eq + vm_compute)` form
  for the front's `hGRIND_even` 161641 step
  stack-overflowed deterministically inside the
  long `hsteps_trans` chain although the identical
  text compiles standalone; the identities are
  factored into standalone lemmas `NUM53a`–`d`
  (323286 = 2·161641 + 4; 175058 = S 175057;
  646578 = 2·323287 + 4; 350961 = S 350960) and the
  step blocks use plain `rewrite`. (2) The S-form
  conversions of the closing lemmas' applies
  overflow at unary depth ~646579; the goals'
  numerals are first rewritten to the lemmas'
  computed forms via further standalone identities
  `NUM53e`–`r` (646579 = S 646578 and kin). Step
  scripts otherwise verbatim; no statement changed.

### Grind22.v — the TOP7 eighth descent, and the TAIL2_END9 core — Phase 54

- **`TOP54_TO_TOP8`**: TOP7's front (TUP +
  `hGRIND_even` 323287 + TUP2_1 + TDN + TUP)
  reaches GRIND8, and **DIPGRIND (646578,
  2(j − 646581))** lands on the DIP8 spine
  `HC [350961; 109099; 62236; 6030; 630; 191; 113;
  33; 19; 0] 0 3 2 ((1, 2)^646578 ++ W)`,
  W = ((2(j − 646581), 2) :: (1, 1) ::
  (1, 2)^(β − 1)).
- **`CASCADE54`** (a fixed parse of 176 steps;
  every frame and counter a literal; stated for
  an **arbitrary tail w**): 78 primitive steps
  (26 TDN, 13 TUP2_1, 11 PUSH, 9 POP, 7 PX2A,
  3 PX2B0, 3 PX2Bgen, 3 PUSHX, 2 TRANS2_1,
  1 PX2A0), 39 TUP, 26 pop12, 16 DIPGRIND levels
  — (109097, 132761), (6028, 50174), (189, 246),
  (31, 45), (3, 5), (3, 2), (12062, 26044),
  (427, 5415), (46, 167), (1026, 3357), (51, 423),
  (51, 2), (109, 199), (3, 39), (3, 2), (13, 7) —
  10 `hGRIND_even`, 5 `CLEANG_odd`, 2
  `CLEANG_even`; it regrows a **seven-block**
  frame (the frame shrinks from nine blocks);
  landing at the **TOP8 state**
  `HB [135142; 27487; 14322; 1260; 147; 20; 0]
  864782 1 1425923 W`. Proved as the composition
  of the consecutive sub-lemmas `CASCADE54a`–`e`
  (44 / 44 / 44 / 43 / 1 steps).
- **The TOP8 closings** by r8 = 2(j − 646581):
  r8 = 2 (**`TOP54_2`**: TRANS2_1 +
  CASCADE_POPFIN, A = 1425923 + β); r8 = 4
  (**`TOP54_4`**: TUP + `hGRIND_even` 712959 +
  TRANS2_2 + CASCADE_POPFIN, A = β + 2); r8 = 6
  (**`TOP54_6`**: TUP + `hGRIND_even` 712959 +
  TUP2_1 + TDN + TRANS2_1 + CASCADE_POPFIN,
  A = β + 4); and band 8, 8 ≤ r8 ≤ 2851850
  (**`TOP54_BAND`**, r8 = 2j₈, 4 ≤ j₈ ≤ 1425925:
  the pair (r8 − 6, 2) at counter 1425922 grinds
  cleanly by CLEANG_even — the floor
  (r8 − 8)/2 + 1 ≤ 1425922 is exactly
  r8 ≤ 2851850 — then TRANS2_1 + CASCADE_POPFIN,
  A = r8 + β − 2).
  Part 3 of `hsim54.py` asserts the GRIND9 state
  and the DIPGRIND (1425922, r8 − 2851850)
  landing at j = 2072507 / 2072508 / 2200000.
- **`TAIL2_END8_of54` — PROVED modulo
  TAIL2_END9**: TAIL2_END8 holds for
  646582 ≤ j ≤ 2072506 unconditionally, and for
  j ≥ 2072507 assuming TAIL2_END9.
  **`ESC_ERA_LAW_54` — PROVED modulo
  TAIL2_END9**: the ESC era law for every even
  R ≥ 1278.
- **Conversion fix-ups (Phase 54)**: CASCADE54
  was split into five sub-lemmas from the start
  and the numeral identities factored into
  standalone lemmas (`NUM54a`–`r`), yet three
  further overflow classes appeared at this
  phase's doubled scale. (1) Step 1's repeat-list
  identity `(1, 1) :: (1, 2) :: (1, 2) ::
  repeat (1, 2) 646578 = (1, 1) ::
  repeat (1, 2) 646580` overflows by bare
  `reflexivity` inside this file (it compiles
  standalone); it is factored as `REP54a`, proved
  via the S(S n) identity `NUM54ss`
  (646580 = S (S 646578)). (2) `apply hXXX` with
  the constructor arguments left as evars makes
  evarconv thrash for minutes and then overflow;
  the five primitive constructors (PX2A, PX2A0,
  PX2B0, PX2Bgen, PUSHX) are therefore emitted as
  fully explicit `exact (hsteps_step _ _ _
  (hXXX …) (hsteps_refl _))` terms. (3) The
  closed multiplication conversions of the large
  DIPGRIND / `hGRIND_even` / CLEANG steps
  (2·A + r at A ≥ 20000) recurse to depth ~A;
  they are factored into the standalone
  identities `NUM54X1`–`X4` and rewritten in the
  step blocks, so the applies meet the lemmas'
  arithmetic forms syntactically. A harness-side
  note: `lia` cannot reify `of_num_uint` atoms
  ≳ 646578 in closed goals in this environment,
  so closed side goals in the tail are discharged
  by `closearith` (the `Nat.leb_le` fallback), as
  in Phase 53. Step scripts otherwise verbatim;
  no statement changed.

### Grind23.v — the TOP8 ninth descent, and the TAIL2_END10 core — Phase 55

- **`TOP55_TO_TOP9`**: TOP8's front (TUP +
  `hGRIND_even` 712959 + TUP2_1 + TDN + TUP)
  reaches GRIND9, and **DIPGRIND (1425922,
  2(j − 1425925))** lands on the DIP9 spine
  `HC [864782; 135142; 27487; 14322; 1260; 147;
  20; 0] 0 3 2 ((1, 2)^1425922 ++ W)`,
  W = ((2(j − 1425925), 2) :: (1, 1) ::
  (1, 2)^(β − 1)).
- **`CASCADE55`** (a fixed parse of only 17 steps —
  the shortest cascade of the tail chain so far;
  every frame and counter a literal; stated for
  an **arbitrary tail w**): 8 primitive steps
  (2 PX2A, 2 TDN, 1 PUSHX, 1 POP, 1 TUP2_1,
  1 TRANS2_1), 3 TUP, 2 pop12, a single DIPGRIND
  level — (135140, 594496) — 2 `hGRIND_even`
  (13741, 148884), 1 `CLEANG_even` (297244);
  it regrows a **six-block** frame (the frame
  shrinks from seven blocks); landing at the
  **TOP9 state**
  `HB [297773; 149464; 1260; 147; 20; 0]
  2020419 1 2851851 W`. Proved as the composition
  of the consecutive sub-lemmas `CASCADE55a`–`d`
  (8 / 1 / 7 / 1 steps; the two pop12 landings
  isolated).
- **The TOP9 closings** by r9 = 2(j − 1425925):
  r9 = 2 (**`TOP55_2`**: TRANS2_1 +
  CASCADE_POPFIN, A = 2851851 + β); r9 = 4
  (**`TOP55_4`**: TUP + `hGRIND_even` 1425923 +
  TRANS2_2 + CASCADE_POPFIN, A = β + 2); r9 = 6
  (**`TOP55_6`**: TUP + `hGRIND_even` 1425923 +
  TUP2_1 + TDN + TRANS2_1 + CASCADE_POPFIN,
  A = β + 4); and band 9, 8 ≤ r9 ≤ 5703706
  (**`TOP55_BAND`**, r9 = 2j9, 4 ≤ j9 ≤ 2851853:
  the pair (r9 − 6, 2) at counter 2851850 grinds
  cleanly by CLEANG_even — the floor
  (r9 − 8)/2 + 1 ≤ 2851850 is exactly
  r9 ≤ 5703706 — then TRANS2_1 + CASCADE_POPFIN,
  A = r9 + β − 2).
  Part 3 of `hsim55.py` asserts the GRIND10 state
  and the DIPGRIND (2851850, r9 − 5703706)
  landing at TOP8 j = 4277779 / 4277780 / 4500000.
- **`TAIL2_END9_of55` — PROVED modulo
  TAIL2_END10**: TAIL2_END9 holds for
  1425926 ≤ j ≤ 4277778 unconditionally, and for
  j ≥ 4277779 assuming TAIL2_END10.
  **`ESC_ERA_LAW_55` — PROVED modulo
  TAIL2_END10**: the ESC era law for every even
  R ≥ 1278.
- **Conversion fix-ups (Phase 55)**: CASCADE55
  was split into four sub-lemmas from the start
  and the numeral identities factored into
  standalone lemmas (`NUM55a`–`u3`, `NUM55ss`,
  `REP55a`, `NUM55t1`–`t3`, `NUM55X1`–`X9`);
  the five primitive constructors are emitted as
  fully explicit exact terms and closed side
  goals go through `closearith`, as in Phases
  53–54. One new overflow at the doubled scale:
  in `TOP55_4`, the TRANS2_2 step's stated
  intermediate config (atom numerals 2851851 /
  2020419) no longer unified against the goal
  after the S-form rewrites (NUM55i / NUM55j /
  NUM55b) — the conversion recursed to depth
  2851851; stating the intermediate config in
  the same S-forms (S (S 2851849), S 2020418)
  makes the unification syntactic. No statement
  changed.

### Grind24.v — the TOP9 tenth descent, and the TAIL2_END11 core — Phase 56

- **`TOP56_TO_TOP10`**: TOP9's front (TUP +
  `hGRIND_even` 1425923 + TUP2_1 + TDN + TUP)
  reaches GRIND10, and **DIPGRIND (2851850,
  2(j − 2851853))** lands on the DIP10 spine
  `HC [2020419; 297773; 149464; 1260; 147; 20; 0]
  0 3 2 ((1, 2)^2851850 ++ W)`,
  W = ((2(j − 2851853), 2) :: (1, 1) ::
  (1, 2)^(β − 1)).
- **`CASCADE56`** (a fixed parse of 799 steps —
  a long full-stack unwind again, against
  CASCADE55's 17; every frame and counter a
  literal; stated for an **arbitrary tail w**):
  182 TUP, 117 TDN, 99 pop12, 81 DIPGRIND,
  64 TUP2_1, 51 `hGRIND_even`, 46 PUSH, 37 PX2A,
  31 TRANS2_1, 21 PUSHX, 21 POP, 20 `CLEANG_even`,
  10 `CLEANG_odd`, 9 PX2B0, 8 PX2Bgen, 6 PX2A0,
  4 `hGRIND`; it regrows an **eleven-block** frame
  (the frame grows from six blocks); landing at
  the **TOP10 state**
  `HB [652285; 206767; 138671; 25145; 13306; 4643;
  2871; 335; 235; 42; 19]
  4042956 1 5937475 W`. Proved as the composition
  of the consecutive sub-lemmas `CASCADE56a`–`w`
  (≤ 56 steps each; five pop12 landings with
  max(A, s) ≳ 175000 isolated as singleton
  sub-lemmas with the eqb/vm replace treatment).
- **The TOP10 closings** by r10 = 2(j − 2851853):
  r10 = 2 (**`TOP56_2`**: TRANS2_1 +
  CASCADE_POPFIN, A = 5937475 + β); r10 = 4
  (**`TOP56_4`**: TUP + `hGRIND_even` 2968735 +
  TRANS2_2 + CASCADE_POPFIN, A = β + 2); r10 = 6
  (**`TOP56_6`**: TUP + `hGRIND_even` 2968735 +
  TUP2_1 + TDN + TRANS2_1 + CASCADE_POPFIN,
  A = β + 4); and band 10, 8 ≤ r10 ≤ 11874954
  (**`TOP56_BAND`**, r10 = 2j10,
  4 ≤ j10 ≤ 5937477: the pair (r10 − 6, 2) at
  counter 5937474 grinds cleanly by CLEANG_even —
  the floor (r10 − 8)/2 + 1 ≤ 5937474 is exactly
  r10 ≤ 11874954 — then TRANS2_1 + CASCADE_POPFIN,
  A = r10 + β − 2).
  Parts 2–3 of `hsim56.py` assert the TOP10 finals
  verbatim at eight (j10, β) points and the
  GRIND11 state + DIPGRIND (5937474,
  r10 − 11874954) landing at j10 = 5937478 /
  5937479 / 6148147.
- **`TAIL2_END10_of56` — PROVED modulo
  TAIL2_END11**: TAIL2_END10 holds for
  2851854 ≤ j ≤ 8789330 unconditionally, and for
  j ≥ 8789331 assuming TAIL2_END11.
  **`ESC_ERA_LAW_56` — PROVED modulo
  TAIL2_END11**: the ESC era law for every even
  R ≥ 1278.
- **Conversion fix-ups (Phase 56)**: CASCADE56
  was split into twenty-three sub-lemmas from
  the start and the numeral identities factored
  into standalone lemmas (`NUM56a`–`k`, `NUM56m`,
  `NUM56n`, `NUM56ss`, `REP56a`–`c`,
  `NUM56t1`–`t7`, `NUM56tb1`–`tb3`,
  `NUM56tc1`–`tc3`, `NUM56X1`–`X48`); the five
  primitive constructors are emitted as fully
  explicit exact terms and closed side goals go
  through `closearith`, as in Phases 52–55. One
  new threshold learned: S-form rewrite lemmas
  (atom = S …) only apply to atoms ≥ 7426 (the
  `of_num_uint` abstract-large-number threshold);
  below it the literal is already unary, the
  rewrite is a no-op that Coq rejects, and the
  constructor pattern unifies with the unary form
  directly — the one affected site (the
  cascade-step-6 PX2A at p = 1260) simply drops
  that rewrite. The Phase 55 S-form lesson was
  applied pre-emptively at every site with atoms
  ≥ 100000 (counters, shuttles and frame heads in
  subtraction/successor form). No statement
  changed.

### Grind25.v — the TOP10 eleventh descent, and the TAIL2_END12 core — Phase 57

- **`TOP57_TO_TOP11`**: TOP10's front (TUP +
  `hGRIND_even` 2968735 + TUP2_1 + TDN + TUP)
  reaches GRIND11, and **DIPGRIND (5937474,
  2(j − 5937477))** lands on the DIP11 spine
  `HC [4042956; 652285; 206767; 138671; 25145;
  13306; 4643; 2871; 335; 235; 42; 19]
  0 3 2 ((1, 2)^5937474 ++ W)`,
  W = ((2(j − 5937477), 2) :: (1, 1) ::
  (1, 2)^(β − 1)). (The front reuses Grind24.v's
  `NUM56h` / `NUM56a` / `NUM56b` / `NUM56i`
  verbatim — same constants.)
- **`CASCADE57`** (a fixed parse of only 17 steps —
  short again, the CASCADE55 pattern, against
  CASCADE56's 799; every frame and counter a
  literal; stated for an **arbitrary tail w**):
  3 TUP, 2 TDN, 2 PX2A, 2 pop12, 1 PUSH,
  1 DIPGRIND (a single level (652283, 2738384)),
  1 `hGRIND` 103381, 1 POP, 1 `hGRIND_even` 755667,
  1 TUP2_1, 1 `CLEANG_even` 1369188, 1 TRANS2_1;
  the frame **shrinks** from eleven blocks to
  ten; landing at the **TOP11 state**
  `HB [1511339; 790956; 25145; 13306; 4643; 2871;
  335; 235; 42; 19]
  8675859 1 11874955 W`. Proved as the composition
  of the consecutive sub-lemmas `CASCADE57a`–`d`
  (steps 1–8, 9, 10–16, 17).
- **The TOP11 closings** by r11′ = 2(j − 5937477):
  r11′ = 2 (**`TOP57_2`**: TRANS2_1 +
  CASCADE_POPFIN, A = 11874955 + β); r11′ = 4
  (**`TOP57_4`**: TUP + `hGRIND_even` 5937475 +
  TRANS2_2 + CASCADE_POPFIN, A = β + 2); r11′ = 6
  (**`TOP57_6`**: TUP + `hGRIND_even` 5937475 +
  TUP2_1 + TDN + TRANS2_1 + CASCADE_POPFIN,
  A = β + 4); and band 11, 8 ≤ r11′ ≤ 23749914
  (**`TOP57_BAND`**, r11′ = 2j11,
  4 ≤ j11 ≤ 11874957: the pair (r11′ − 6, 2) at
  counter 11874954 grinds cleanly by CLEANG_even —
  the floor (r11′ − 8)/2 + 1 ≤ 11874954 is exactly
  r11′ ≤ 23749914 — then TRANS2_1 + CASCADE_POPFIN,
  A = r11′ + β − 2).
  Parts 2–3 of `hsim57.py` assert the TOP11 finals
  verbatim at eight (j11, β) points and the
  GRIND12 state + DIPGRIND (11874954,
  r11′ − 23749914) landing at j11 = 11874958 /
  11874959 / 12500000.
- **`TAIL2_END11_of57` — PROVED modulo
  TAIL2_END12**: TAIL2_END11 holds for
  5937478 ≤ j ≤ 17812434 unconditionally, and for
  j ≥ 17812435 assuming TAIL2_END12.
  **`ESC_ERA_LAW_57` — PROVED modulo
  TAIL2_END12**: the ESC era law for every even
  R ≥ 1278.
- **Conversion fix-ups (Phase 57)**: none needed —
  the Phase 52–56 lessons were applied from the
  start (the cascade split into four sub-lemmas;
  the numeral identities factored into standalone
  lemmas `NUM57a`–`p` (the closings/split subset),
  `NUM57X1`–`X18`, `REP57a`–`c` with their S-form
  companions; the PX2A constructors as fully
  explicit exact terms; closed side goals through
  `closearith`) and no conversion stack overflow
  occurred. No statement changed.

### Loop.v — the cross-era loop assembly — Phase 32

The ascending loop of `168016-proof.md` §4, composed from the
proved components. Entry sections are `entry_sec P beta` :=
`rcsec P (beta − 2) [(1, 2)]`; a `loop_step P beta` is a
positive-length run from `entry_sec P beta` to cfg_sim of
`entry_sec P' beta'` with beta < beta' (hence strictly larger
span: the entry section's β block has length beta).

- **`PASS` — PROVED**: the exit + stage 1 + stage 2 for an
  **arbitrary** frozen prefix P: `STAGE1_exit` (Recoord.v)
  composed with `DSTAGE2` (DiagPass.v) via `run_sim_transfer`:
  run ((Tk K + 6) + (2K² + 13K + 14) + Tk K) from
  `rcsec P K [(1, 2)]` reaches cfg_sim of the escape section
  `rcsec P 0 ((3, 2) :: repeat (1, 2) K)`, for every K ≥ 2.
- **`esc_bridge` — PROVED (definitional)**: over a single-block
  prefix the escape section is *equal* to Esc.v's `esc_src`:
  `rcsec (false :: repeat true L) 0 ((3, 2) :: repeat (1, 2) m)
  = esc_src L m` (both are `mkCfg SC (0 :: 1^L)
  (1 1 0³ 1² (0 1²)^m)`; the rcsec form's leading 1 1 is the
  β block's last two cells). So the ESC era law applies to
  PASS's landing with no further step list.
- **`SETTLED_ITER` — PROVED**: one settled iteration at the
  trajectory prefix: from `entry_sec (entryP 31) (n + 2)`
  (n ≥ 2), RECOORD2_uncond (at B2 = 31, via `sim_entry`) +
  ERA_LAW (at era parameter n + 2) reach cfg_sim of
  `entry_sec (false :: repeat true (n + 19)) (2n + 38)` —
  β ↦ 2β + 34, and the next entry prefix is the single block
  0 1^{n+19}. `SETTLED_ITER_step` packages it as a loop_step.
- **`ERA_GEN` (explicit hypothesis, a Definition)**: the
  general-residue era law in ERA_LAW's shape: for every
  residue ρ and era parameter m ≥ 1, some cost reaches
  cfg_sim of `rcsec P' (rho + 2m + 3) [(1, 2)]` from
  `csec 16 rho 2 ((1, 1) :: repeat (1, 2) (m − 1)) 1`
  (human form, phase19 §2: s₁ = ρ + 2β_E + 2,
  β′ = ρ + 2β_E + 5). `ERA_LAW_GEN` proves the ρ = 29
  instance is ERA_LAW itself. **(Phase 35: PROVED on its
  domain** — odd ρ ≤ 33 — as `ERA_GEN_proved` in EraGen.v;
  the Definition stays as the hypothesis of the conditional
  iteration below, for the residues outside the domain.)
- **`SETTLED_ITER_GEN` — PROVED modulo ERA_GEN**: one settled
  iteration at a general two-block prefix entryP B2
  (B2 ≥ 3): β = n + 2 ↦ β′ = B2 + 2n + 7
  (= ρ + 2β_E + 5 at ρ = B2 − 2). `SETTLED_ITER_GEN_step`
  packages it as a loop_step.
- **`SETTLED_ITER_GEN_odd` — PROVED (Phase 35)**: the same
  iteration with ERA_GEN discharged via `ERA_GEN_proved`:
  unconditional for **odd B2 with 3 ≤ B2 ≤ 35**
  (ρ = B2 − 2 odd, ≤ 33). `SETTLED_ITER_GEN_odd_step`
  packages it as a loop_step.
- **`SETTLED_ITER_GEN_even` — PROVED (Phase 39)**: the same
  iteration at an **even** prefix, via EraEven.v's
  `ERA_GEN_even`: unconditional for **even B2 with
  4 ≤ B2 ≤ 36** (ρ = B2 − 2 = 2k + 2, k ≤ 16). The landing
  differs in shape: β = n + 2 ↦ **β′ = 2n + 8 = 2β + 4**,
  independent of B2 (the rotation puts ρ into the frame,
  not the shuttle). `SETTLED_ITER_GEN_even_step` packages
  it as a loop_step. With the odd case, the settled
  iteration is unconditional for **every 3 ≤ B2 ≤ 36**;
  only B2 ≥ 37 remains on the conditional form above.
- **`ESC_ITER` — PROVED**: one ESC iteration at a
  single-block prefix 0 1^{R+6}: PASS + `esc_bridge` +
  `ESC_ERA_LAW_31` (Grind3.v) reach cfg_sim of an entry
  section with β′ = 2β + 4 and prefix an ESC landing form
  `false :: repeat true (S a) ++ enc pb` with a ≥ β, for
  β ≥ 4 and R in ESC_ERA_LAW_31's range (every even
  R ≤ 40). `ESC_ITER_step` packages it as a loop_step.
- **`ESC_ITER_BIG8` — PROVED modulo CASCADE_LANDING
  (Phase 42)**: one ESC iteration at a single-block
  prefix 0 1^{2M + 52} for every M ≥ 616 (i.e. every
  even R = 2M + 46 ≥ 1278): PASS + `esc_bridge` +
  `ESC_ERA_LAW_42` (Grind10.v) reach cfg_sim of an
  entry section with β′ = 2β + 4, for β ≥ 4.
  `ESC_ITER_BIG8_step` packages it as a loop_step.
  With `ESC_ITER_1276`, every even R is covered —
  unconditionally for R ≤ 1276, modulo the single
  named statement CASCADE_LANDING above it.
- **`TWO_ITERS` — PROVED**: the first two iterations composed
  from the entry landing `entry_tgt 30 n`, for n = 2j + 3
  with j ≤ 12 (iteration 2's residue is R = n + 13 = 2j + 16
  ≤ 40): β = n + 2 ↦ 2n + 38 ↦ **4n + 80**, a single run
  from `entry_tgt 30 n` to cfg_sim of an entry section with
  β = 4n + 80.
- **`loop_chain` / `LOOP_NONHALT` — PROVED**: the abstract
  ascending-loop engine. Given `loop_step` at every entry
  section with β ≥ 4, chains of iterations reach entry
  sections at strictly increasing times (`loop_chain`), so
  the run from any entry section is defined at every length
  N (`LOOP_NONHALT`) — the fuel-based non-halting statement.
- **`NONHALT_FROM_R` — PROVED modulo two explicit
  hypotheses** (lemma parameters, not axioms): from
  `cfg_R`, if **(H_STD)** some run from the first I-section
  `cfg_Isec` reaches cfg_sim of an entry landing
  `entry_tgt (B2 − 1) n` with B2 ≥ 3, n ≥ 2, and
  **(H_LOOP)** `loop_step` holds at every entry section
  with β ≥ 4, then the run from `cfg_R` is total. The
  formation link R → cfg_Isec (150 steps) is
  kernel-verified (Finite.v's `R_reaches_Isec`) and is used
  unconditionally. H_LOOP's discharged instances are
  SETTLED_ITER (B2 = 31), SETTLED_ITER_GEN (general B2,
  modulo ERA_GEN; discharged for odd B2 ≤ 35 by
  SETTLED_ITER_GEN_odd, Phase 35, and for even
  4 ≤ B2 ≤ 36 by SETTLED_ITER_GEN_even, Phase 39 — i.e.
  for every 3 ≤ B2 ≤ 36), ESC_ITER (R ≤ 40) and
  — Phase 33 — **`ESC_ITER_114`** (PASS + `esc_bridge` +
  `ESC_ERA_LAW_114` of Grind4.v: β ↦ 2β + 4 for every even
  R ≤ 114; `ESC_ITER_114_step` packages it as a loop_step)
  and — Phase 37 — **`ESC_ITER_268`** (via
  `ESC_ERA_LAW_268` of Grind6.v: β ↦ 2β + 4 for every even
  R ≤ 268; `ESC_ITER_268_step` packages it as a loop_step)
  and — Phase 38 — **`ESC_ITER_602`** (via
  `ESC_ERA_LAW_602` of Grind7.v: β ↦ 2β + 4 for every even
  R ≤ 602; `ESC_ITER_602_step` packages it as a loop_step)
  and — Phase 40 — **`ESC_ITER_1276`** (via
  `ESC_ERA_LAW_1276` of Grind8.v: β ↦ 2β + 4 for every even
  R ≤ 1276; `ESC_ITER_1276_step` packages it as a loop_step)
  and — Phase 42 — **`ESC_ITER_BIG8`** (via
  `ESC_ERA_LAW_42` of Grind10.v: β ↦ 2β + 4 for every even
  R ≥ 1278, modulo CASCADE_LANDING; `ESC_ITER_BIG8_step`
  packages it as a loop_step)
  and — Phase 43 — **`ESC_ITER_BIG8_43`** (via
  `ESC_ERA_LAW_43` of Grind11.v: β ↦ 2β + 4 for every even
  R ≥ 1278, modulo CASCADE_STAGE4_BIG only;
  `ESC_ITER_BIG8_43_step` packages it as a loop_step)
  and — Phase 44 — **`ESC_ITER_BIG8_44`** (via
  `ESC_ERA_LAW_44` of Grind12.v: β ↦ 2β + 4 for every even
  R ≥ 1278, modulo CASCADE_STAGE4_TAIL only;
  `ESC_ITER_BIG8_44_step` packages it as a loop_step);
  its undischarged instances are exactly the ESC entries
  at R ≥ 1278 modulo CASCADE_STAGE4_TAIL (the phase-8
  cascade past stage D: entry and stages A–C mechanised
  in Grind9.v, Phase 41; the landing's last two stages
  and the whole reduction proved in Grind10.v, Phase 42;
  the cascade's stages 1–3 proved in the era regime and
  the landing reduced to the stage-4 boundary grind in
  Grind11.v, Phase 43; the stage-4 grind's segments
  mechanised and the core reduced to the bottom-frame
  tail in Grind12.v, Phase 44 — see the Grind12.v
  section),
  the settled entries at B2 ≥ 37 (residues beyond the
  frame-16 era laws of both parities, fenced in
  EraGen.v / EraEven.v),
  and the entry sections over ESC landing prefixes
  (iterations ≥ 3). H_STD is component #10's remaining
  assembly (see the table) plus the #11 exit dichotomy,
  human-proved but not mechanised.
  **(Phase 34: H_STD is DISCHARGED — see the Std.v section
  below; `NONHALT_FROM_R_std` in Std.v is this assembly
  with only H_LOOP remaining.)**

### Std.v — the standard-regime assembly (H_STD discharged) — Phase 34

The totality of the standard regime from the first I-section,
as one word-model chain at the trajectory's frozen prefix
pb = [17] (see the Phase 34 summary at the top of this file
for the identifications and the pre-verification).

- **`STD_cycle` — PROVED**: one grind/collapse cycle:
  `hsteps (HC pb A (2t + 3) 2 [] G) (HC pb A (2t + 5) 2 [] (G − 2))`
  for t + 1 ≤ A and G ≥ 3 — `hGRIND t` (Grind2.v) followed by
  `hSTGA` (Grind.v). The four bounce rules inside the grind
  preserve G; Stage A sends G ↦ G − 2 (component #11's
  bookkeeping, at chain level).
- **`STD_cycles` — PROVED**: k cycles iterated (induction on
  k): G = 2k + 2 descends to G = 2, the grind parameter
  rising t ↦ t + k, under the accumulated floor t + k + 1 ≤ A.
- **`STD_reach_entry` — PROVED**: the regime totality in
  general form: from any C-section `HC pb A 1 2 [] (2k + 6)`
  (g0 = 1, s = 2, w = [1], even G = 2k + 6 ≥ 6) with
  k + 2 ≤ A, the chain `hTDN` + `hSTGA` + (k + 1) cycles +
  final `hGRIND (k + 1)` reaches `HB pb A 1 (2k + 8) [] 2` —
  the w = [1] B-section at G = 2, i.e. the #11 exit. This is
  the exit branch of the dichotomy; the "runs forever"
  branch cannot occur for an empty-stack section, since
  every grind terminates (hGRIND is a proved chain) and G
  strictly decreases at every collapse.
- **`STD_chain` — PROVED**: the trajectory instance
  (k = 64): `hsteps (HC [17] 95 1 2 [] 134)
  (HB [17] 95 1 136 [] 2)` — 66 Stage A collapses, floors
  66 ≤ 95.
- **`Isec_hcfg` / `final_entry_src` — PROVED (definitional)**:
  `cfg_Isec = hcfg (HC [17] 95 1 2 [] 134)` and
  `hcfg (HB [17] 95 1 136 [] 2) = entry_src 95 136`, both by
  `reflexivity`.
- **`H_STD_proved` — PROVED**: `hsteps_sound` on `STD_chain`,
  transported through the two identifications and closed by
  Mirror.v's `ENTRY` (148 = 136 + 12 steps): some run from
  `cfg_Isec` reaches `entry_tgt 95 136` exactly — H_STD's
  existential with (B2, n) = (96, 136).
- **`NONHALT_FROM_R_std` — PROVED**: `NONHALT_FROM_R` with
  its first hypothesis replaced by `H_STD_proved`; the
  headline assembly now has the single hypothesis H_LOOP.
  `Print Assumptions` on all eight Std.v headlines:
  **“Closed under the global context.”**

## Component-by-component status (table of `168016-proof.md` §1)

| # | Component | Mechanisation status |
|---|---|---|
| 1 | First family S (arrivals, period law) | **Finite instances proved** (blank→S(2), S(2)→S(4), Finite.v). General S(k) induction **not started**. |
| 2 | The k = 56 break | **Not started** (finite but ≈3.2×10⁹ steps to S(56) — kernel computation infeasible; needs the analytic cascade or a certified simulation argument). |
| 3 | Transient to S′ (≈5.15×10¹⁰ steps) | **Not started** (same infeasibility). |
| 4 | S′ periods (general induction) | **Finite instances proved** (S′(2)→S′(4), S′(4)→S′(6)). The general proof (Interval/Return lemmas) **not started**. |
| 5 | The m = 132 period (analytic) | **Not started** (depends on #4 general form). |
| 6 | D(132,66) → R, 403,455 steps | **PROVED** (Finite.v). |
| 7 | R is the entry config | **Not a Rocq component** — a statement about the external phase10 simulation; corroboration only, the proof does not depend on it. |
| 8 | Halt criterion (M1–M4) | **PROVED** (TM.v, complete). |
| 9 | Formation R → first I-section, 150 steps | **PROVED** (Finite.v). |
| 10 | Standard regime: five rules total on I, I preserved, event-clean | **Rule soundness PROVED** (Phase 25: TUP added; all five rules — TDN/PUSH/POP-general/TUP/Stage A — are proved for all parameters in Sections.v). **Assembly DISCHARGED for the trajectory (Phase 34, Std.v)**: hypothesis **H_STD** of Loop.v's `NONHALT_FROM_R` is proved (`H_STD_proved`, (B2, n) = (96, 136)) by exhibiting the concrete chain from `cfg_Isec` — TDN + Stage A + 65 grind/collapse cycles (`STD_cycle` = `hGRIND t` + `hSTGA`) + final `hGRIND 65` — through `hsteps_sound` and `ENTRY`; `NONHALT_FROM_R_std` restates the assembly with only H_LOOP remaining. The event-cleanliness reading is discharged per rule (each `run … = Some …` certifies no halting step en route, via `halt_iff`). Not formalised, and no longer load-bearing: the invariant-I⁺ preservation induction over an *arbitrary* rule sequence. |
| 11 | G bookkeeping (only Stage A changes G, by −2) | **PROVED (discharged by the five statements, Phase 25)** — see Sections.v summary above. |
| 12 | Right-edge entry excursion (cost s + 12) | **PROVED** (Phase 25: `ENTRY` + `ENTRY_tape`, Mirror.v; generalised to abstract tails as `ENTRY_gen`, Era.v, Phase 27). |
| 13 | Right-edge mirror rules + invariant RI | **PROVED** (Phase 25: RTDN/RPUSH/RPOP/RTUP/RPROBE + `RPROBE_tape` + RI parity preservation, Mirror.v). The joint invariant J of the token pass belongs to #14. |
| 14 | Token pass / Cycle Lemma (min β = β_E − k) | **PROVED** (Phase 26: `CYCLE` with duration Dk k = 3·2^{k+3} − 4, `CYCLE_H` attainment of H_k at word β = β_E − k, orbit lower bound via `borbit_cycle` + `borbit_lb`, TokenPass.v). |
| 15 | The β = 2 exit (H_{β_E−2} at T(β_E); X(β_E) successor) | **PROVED** (Phase 26: `EXIT` + `EXIT_time` + `EXIT_entry`, TokenPass.v; finite instances β_E = 4, 8 also kernel-verified in Finite.v). |
| 16 | Re-coordinatisation to the single-block I-frame | **PROVED in full** (Phase 27, Recoord.v: `STAGE1`/`STAGE1_exit`, `STAGE3` for all B2 ≥ 2; Phase 30: stage 2 in general — `DSTAGE2` for every frozen prefix, DiagPass.v — giving `STAGE2_proved` and the unconditional composition `RECOORD2_uncond`). The seven kernel-verified stage-2 instances (B2 = 31 for n ∈ {2, 4, 6, 8, 10}; n = 2 for B2 ∈ {15, 47}) remain as regression checks. The single-block (ESC) frame's delivered pieces are in Esc.v (see #19). |
| 17 | REGEN; POP-general | **PROVED** (Phase 25: POP-general in Sections.v (Phase 23); `REGEN` assembled from POP_terminal + StageA_blank + PUSH_T, with `REGEN_tape`). |
| 18 | Era / reset map (Grind Lemma G′, s₁ = 2β_E + 31, β′ = 2β_E + 34) | **Deviation-free assembly PROVED** (Phase 27, Era.v: `ENTRY_gen`, `GRIND` (G′ endpoint form, frame floor as its hypothesis), `POP_CHAIN`, `ERA_LAW` with s₁ = 2β_E + 31, odd-G excluded, β′ = 2β_E + 34 > β_E). **Fenced**: the dip clause as a sequence statement (precise statement + route in the Era.v summary above; the Loop.v assembly does not use it — ERA_LAW discharges GRIND's floor directly). **Cross-era loop assembly DONE** (Phase 32, Loop.v: `PASS`, `SETTLED_ITER`, `ESC_ITER`, `TWO_ITERS`, `LOOP_NONHALT`, `NONHALT_FROM_R`; Phase 33: `ESC_ITER_114`), modulo the explicit hypotheses H_STD (#10 — **discharged Phase 34**, Std.v), ERA_GEN (**proved on its domain — odd ρ ≤ 33 — Phase 35**, EraGen.v; the general settled iteration is discharged for odd B2 ≤ 35 via `SETTLED_ITER_GEN_odd`) and, **Phase 39**, the even era law `ERA_GEN_even` (EraEven.v: even ρ ≤ 34, β′ = 2m + 4 independent of ρ; the general settled iteration is discharged for even 4 ≤ B2 ≤ 36 via `SETTLED_ITER_GEN_even` — together: every 3 ≤ B2 ≤ 36) and the undischarged H_LOOP instances (ESC entries at R ≥ 1278, modulo CASCADE_LANDING since Phase 42, reduced to modulo CASCADE_STAGE4_BIG in Phase 43, and to modulo CASCADE_STAGE4_TAIL in Phase 44 (Grind12.v: GG_boundary + the stage-4 segments SEG1–T4 mechanised; the residual is the tail traversal at the bottom frame []); settled entries at B2 ≥ 37; ESC-landing prefixes). |
| 19 | Re-formation (iteration 2) + deviation rules (PUSHX, PX2A/PX2B, TRANS2/TUP2, CGAP2; G″ induction) | **Step lists PROVED** (Phase 27, Esc.v: `POP2`, `PROBE_PREFIX`; Phase 28, Dev.v: PUSHX + follow-on, PX2A (incl. b = 2), PX2B b = 2..6, CGAP2 probe + both dispatches, TUP2 k = 1, TRANS2 k = 1/2, TUP2 defect with the F-3-corrected landing — all for all parameters). **Word model PROVED** (Phase 28, Grind.v: frame-general lists, `hstep` (20 rules) + `hstep_sound`/`hsteps_sound`, `grind_prefix` + `grind_prefix_dev`, `pred_cases`). **G″ endpoint induction PROVED in the clean regime and at the ESC frame** (Phase 29, Grind2.v: `hGRIND`, `GG_clean` for all frames under the floor, `hGRIND_dev` for the boundary frame, `ESC_GRIND_10`); **era stack invariant + Predecessor discharge PROVED** (`grind_inv`, `PRED_inv`, `PUSHX_only`, threaded `hstepsP` grind chains); **ESC-era law β_next = 2β + 4 PROVED for R ∈ {2, 4, 6, 8, 10}** (`ESC_ERA_LAW`). **Re-basing segment PROVED** (Phase 31, Grind3.v: `REBASE` from the F-4-corrected source, `ESC_GRIND_BIG`, endpoints for R = 12 / 14 / 2m + 16) and **ESC-era law extended to every even R ≤ 40** (`ESC_ERA_LAW_31`). **Second re-basing PROVED for R ≤ 114** (Phase 33, Grind4.v: `hGRIND_dev5` (the pb = [5] deviated grind, base case `hPX2B5`), `hGRIND_even`, `rounds_from4`/`rounds_from6`, endpoints for R = 42 / 44 / 2m + 46, `ESC_ERA_LAW_33`, and the combined **`ESC_ERA_LAW_114`**). **Third re-basing PROVED through R ≤ 268** (Phase 37, Grind6.v: the merged unwind — `DEV20_DESCEND`, `GRIND16_MID`, `PHASE3_DEEP`, endpoints `ESC_TO_REGEN_116` / `_118` / `_120` / `ESC_TO_REGEN_BIG3`, and the combined **`ESC_ERA_LAW_268`**). **Phase-6 merged unwind PROVED through R ≤ 602** (Phase 38, Grind7.v: the general boundary tools `LOOPN` and `DIPDESC` (the t = a2 descent, no floor hypothesis), `GRIND39_MID`, `TAIL2`, `PHASE6_PREFIX`, `PHASE6_TO_MID`, endpoints `ESC_TO_REGEN_112` / `_113` / `_114` / `ESC_TO_REGEN_BIG6`, and the combined **`ESC_ERA_LAW_602`**). **Phase-7 merged unwind PROVED through R ≤ 1276** (Phase 40, Grind8.v: `GRIND108_MID`, `PHASE7_TRANS19`, `PHASE7_TRANS42`, `PHASE7_TO_MID`, endpoints `ESC_TO_REGEN_604` / `_606` / `_608` / `ESC_TO_REGEN_BIG7`, and the combined **`ESC_ERA_LAW_1276`**). **Phase-8 entry + continuation stages A–C PROVED** (Phase 41, Grind9.v: `DIPDESC_even`, `PHASE8_TO_MID`, `PHASE8_STAGE_A` / `_B` / `_C`, `PHASE8_TO_STAGE_D`; new step list `PX2Bgen` (Dev.v) / constructor `hPX2Bgen` (Grind.v) for the stage-A dip at [19]). **Phase-8 cascade landing reduced to one statement** (Phase 42, Grind10.v: `CASCADE_STAGE4` and `CASCADE_POPFIN` — the cascade's last two stages — PROVED in general; `ESC_TO_REGEN_BIG8_of` / `ESC_ERA_LAW_42` PROVED modulo `CASCADE_LANDING`; Phase 41's "not an era REGEN landing" reading corrected — the cascade's terminal IS the era-landing shape, closed at machine level by `REGEN_gen` for arbitrary pb; evidence `hsim42.py`, incl. the odd-residue parity fence s = 2b + r2). **Cascade stages 1–3 PROVED in the era regime** (Phase 43, Grind11.v: `GG_odd` — the odd-pair g0 = 1 totality over an arbitrary deeper tail, floor m + 1 ≤ a2 — `CASCADE_STAGE1`, the merged `CASCADE_STAGE23` with its r2 = 2 / r2 = 4 dispatch branches, and the five-way stage-4 dispatch in `CASCADE_LANDING_of`, incl. the M = 618 degeneration; evidence `hsim43.py`). **Stage-4 boundary grind segments PROVED** (Phase 44, Grind12.v: `GG_boundary` — the dip-aware rounds totality: a − 1 clean rounds via `GG_rounds_part`, then the budget-exhaustion round through `DIPDESC` — `STAGE4_SEG1`, `STAGE4_SEG2`, `STAGE4_T1`, `STAGE4_T2`, `STAGE4_T3`, `STAGE4_T4`, and `CASCADE_STAGE4_BIG_of`: CASCADE_STAGE4_BIG modulo CASCADE_STAGE4_TAIL; evidence `hsim44.py`). **Cascade residual reduced to `TAIL2_END2`** (Phase 45, Grind13.v: the stage-4 tail mechanised at the era slice, residual `TAIL2_BIG`; Phase 46, Grind14.v: the TAIL2_BIG descent a fixed parse — `DESCENT46` — TAIL2_BIG proved for vM ≤ 5365, residual `TAIL2_END`; Phase 47, Grind15.v: the END re-descent a fixed parse `CASCADE47` at an arbitrary tail — not a return to END — TAIL2_END proved for the first k-band 3714 ≤ k ≤ 11142, residual `TAIL2_END2`, the TOP-state totality at ρ = 2j, j ≥ 7430, where the second descent is a new cascade with different constants, so the bands are finite parses rather than a cycle induction; evidence `hsim45.py` / `hsim46.py` / `hsim47.py`). The ESC iteration is composed into the cross-era loop in Loop.v (`ESC_ITER`, `TWO_ITERS`, Phase 32; `ESC_ITER_114`, Phase 33; `ESC_ITER_268`, Phase 37; `ESC_ITER_602`, Phase 38; `ESC_ITER_1276`, Phase 40; `ESC_ITER_BIG8`, Phase 42, modulo CASCADE_LANDING; `ESC_ITER_BIG8_43`, Phase 43, modulo CASCADE_STAGE4_BIG; `ESC_ITER_BIG8_44`, Phase 44, modulo CASCADE_STAGE4_TAIL; `ESC_ITER_BIG8_45`, Phase 45, modulo TAIL2_BIG — the tail mechanised at the era slice in Grind13.v; `ESC_ITER_BIG8_46`, Phase 46, modulo TAIL2_END — the TAIL2_BIG descent mechanised in Grind14.v, TAIL2_BIG proved for vM ≤ 5365; `ESC_ITER_BIG8_47`, Phase 47, modulo TAIL2_END2 — the END re-descent mechanised in Grind15.v, TAIL2_END proved for 3714 ≤ k ≤ 11142; `ESC_ITER_BIG8_48`, Phase 48, modulo TAIL2_END3 — the TOP second descent mechanised in Grind16.v, TAIL2_END2 proved for 7430 ≤ j ≤ 23730; `ESC_ITER_BIG8_49`, Phase 49, modulo TAIL2_END4 — the TOP2 third descent mechanised in Grind17.v, TAIL2_END3 proved for 16302 ≤ j ≤ 48906; `ESC_ITER_BIG8_50`, Phase 50, modulo TAIL2_END5 — the TOP3 fourth descent mechanised in Grind18.v, TAIL2_END4 proved for 32606 ≤ j ≤ 99728; `ESC_ITER_BIG8_51`, Phase 51, modulo TAIL2_END6 — the TOP4 fifth descent mechanised in Grind19.v, TAIL2_END5 proved for 67124 ≤ j ≤ 201372; `ESC_ITER_BIG8_52`, Phase 52, modulo TAIL2_END7 — the TOP5 sixth descent mechanised in Grind20.v, TAIL2_END6 proved for 134250 ≤ j ≤ 457538; `ESC_ITER_BIG8_53`, Phase 53, modulo TAIL2_END8 — the TOP6 seventh descent mechanised in Grind21.v, TAIL2_END7 proved for 323290 ≤ j ≤ 969870; `ESC_ITER_BIG8_54`, Phase 54, modulo TAIL2_END9 — the TOP7 eighth descent mechanised in Grind22.v, TAIL2_END8 proved for 646582 ≤ j ≤ 2072506; `ESC_ITER_BIG8_55`, Phase 55, modulo TAIL2_END10 — the TOP8 ninth descent mechanised in Grind23.v, TAIL2_END9 proved for 1425926 ≤ j ≤ 4277778; `ESC_ITER_BIG8_56`, Phase 56, modulo TAIL2_END11 — the TOP9 tenth descent mechanised in Grind24.v, TAIL2_END10 proved for 2851854 ≤ j ≤ 8789330; `ESC_ITER_BIG8_57`, Phase 57, modulo TAIL2_END12 — the TOP10 eleventh descent mechanised in Grind25.v, TAIL2_END11 proved for 5937478 ≤ j ≤ 17812434; `ESC_ITER_BIG8_58`, Phase 58, modulo TAIL2_END13 — the TOP11 twelfth descent mechanised in Grind26.v + Grind26a–g.v, TAIL2_END12 proved for 11874958 ≤ j ≤ 41278052; `ESC_ITER_BIG8_59`, Phase 59, modulo TAIL2_END14 — the TOP12 thirteenth descent mechanised in Grind27.v + Grind27a–o.v + Grind27b–g.v, TAIL2_END13 proved for 29403096 ≤ j ≤ 88209288; `ESC_ITER_BIG8_60`, Phase 60, modulo TAIL2_END15 — the TOP13 fourteenth descent mechanised in Grind28.v + Grind28a–am.v + Grind28ag–al.v + Grind28l–p.v, TAIL2_END14 proved for 58806194 ≤ j ≤ 194791432); the R ≥ 1278 instances modulo TAIL2_END15 are the remaining ESC instances of hypothesis H_LOOP there. (The fenced TUP2 stage-2 shape (k ≥ 2, r_k = 1) is proven unreachable in era grinds at human level; it remains fenced.) |

## Remaining components — precise statements, obstructions, routes

- **#14 Cycle Lemma Γ — DONE (Phase 26, TokenPass.v).** Formalised as
  documented: B-start word model with invariant J (`Jg`), the two round
  maps and the composed map Ψ proved from the mirror rules, the Suffix
  Lemma as step-level transports (`psi_step_front`, `psi_step_last2f`),
  the orbit recursion (`borbit_cycle`) by induction on k, Γ as `CYCLE`
  with D_k = 3·2^{k+3} − 4, and the min-β facts as `CYCLE_H`
  (attainment) + `borbit_lb` (orbit lower bound) at section granularity.
- **#15 exit (general) — DONE (Phase 26, TokenPass.v).** `EXIT`:
  H_{β_E−2} is reached at Tk(β_E − 2) (closed form `EXIT_time`) and the
  RTDN step list fires event-clean, landing cfg_sim at the B-section
  (B, 4, (1^{β_E−2}), (2^{β_E−2})) in shifted coordinates;
  `EXIT_entry` instantiates at the entry prefix. Instances β_E = 4, 8
  remain kernel-verified (Finite.v).
- **#16 stage 2 (general) — DONE (Phase 30, DiagPass.v).** Proved as
  `DSTAGE2` for every frozen prefix P (stronger than the `entryP B2`
  instance `RECOORD2` needed): the descent + walk decomposition, with
  the descent orbit built by the T₁/join/T₂ recursion over `fchain`
  (the `wok`-carrying `borbit` analogue) at cost `bcost k`, and the
  walk iterated at cost `Dsum n`. `STAGE2_proved` and
  `RECOORD2_uncond` in Recoord.v discharge #16's two-block landing
  unconditionally. The route taken differs slightly from the one
  sketched in Phase 27: the orbit recursion is on the descent's own
  B-start chain (T₁ = last gap + 2 with block + 1, T₂ = last gap − 2
  with a gap 3 appended), not on the Phase 17 suffix recursion
  directly; the suffix enters only through `psi_step_front_list`
  (DESC's carried suffix) and the walk's nested descents.
- **#16 stage 1 / stage 3 — DONE (Phase 27, Recoord.v)** as itemised
  above; `RECOORD2` composes all three stages with the exit.
- **#18 era law — deviation-free assembly DONE (Phase 27, Era.v).**
  Remaining: (a) the dip clause as a sequence statement (statement and
  route in the Era.v summary; not used by the Phase 32 assembly);
  (b) the **general-residue era law — DONE on its domain
  (Phase 35, EraGen.v).** `ERA_GEN_proved`: Loop.v's `ERA_GEN`
  statement for every odd ρ ≤ 33 and every m ≥ 1, by Era.v's
  assembly with ρ = 2t + 1 (absorption `GRIND` at t − 1,
  resp. `TDN` at ρ = 1; POP_CHAIN bookkeeping
  s₁ = ρ + 2β_E + 2; the era-loop invariant
  s + G = ρ + 2β_E + 5 over J = t + m cycles). The frame
  a2 = 16 is NOT replaced by a general frame: it is the
  settled frame's own constant (stage 3 lands at a = 16 for
  every two-block prefix), and both floor families (residue
  grind; era-loop grinds) bound t ≤ 16, i.e. ρ ≤ 33.
  Fenced, with machine-checked obstructions
  (`rocq/era_gen_verify.py`): ρ ≥ 35 odd (the grind's dip
  (ρ − 1)/2 exceeds the frame; the absorption landing is
  never reached at (35, 1) in 20,000,000 steps) and ρ even
  (G′ is odd-only — the absorption landing is never
  reached at (30, 1) — and the Stage-A era's G parity is
  load-bearing). Loop.v's `SETTLED_ITER_GEN_odd`
  discharges the general settled iteration for odd
  B2 ≤ 35. **Phase 39 update**: the ρ-even fence was a
  fence of ERA_GEN's shape; the even era law is proved on
  the rotation shape in EraEven.v (`ERA_GEN_even`, even
  ρ ≤ 34), and Loop.v's `SETTLED_ITER_GEN_even`
  discharges the even settled iterations for
  4 ≤ B2 ≤ 36 — the settled iteration is unconditional
  for every 3 ≤ B2 ≤ 36. Only ρ ≥ 35 (B2 ≥ 37) remains
  fenced, in both parities, with the beyond-frame
  behaviour documented in EraEven.v's section
  (`rocq/era_fence35_verify.py`).
- **Cross-era loop assembly — DONE (Phase 32, Loop.v)**, modulo
  three precisely-stated residuals, all carried as explicit lemma
  parameters (never axioms/admits) in `NONHALT_FROM_R`:
  **(H_STD) — DONE (Phase 34, Std.v).** The route taken is
  the G-descent bookkeeping directly, at the trajectory
  instance: `cfg_Isec` is definitionally the word-model
  section `HC [17] 95 1 2 [] 134`, the exit section
  `HB [17] 95 1 136 [] 2` is definitionally `entry_src 95 136`,
  and the chain between them is `hTDN` + `hSTGA` + 65
  grind/collapse cycles (`hGRIND t` + `hSTGA`, floors
  t + 1 ≤ 95) + `hGRIND 65` (`STD_chain`), closed by
  `ENTRY` to `entry_tgt 95 136` — (B2, n) = (96, 136),
  66 collapses, G: 134 → 2 (`H_STD_proved`;
  `NONHALT_FROM_R_std` is the assembly with H_STD
  discharged). The general I⁺-preservation induction over
  arbitrary rule sequences was not needed: H_STD quantifies
  only over the trajectory from `cfg_Isec`, whose rule
  sequence is the exhibited chain. **(ERA_GEN) — DONE on
  its domain (Phase 35,** EraGen.v: odd ρ ≤ 33); the
  complementary even residues are **DONE in Phase 39**
  (EraEven.v: even ρ ≤ 34, on the rotation shape); only
  ρ ≥ 35 remains fenced, in both parities, with
  machine-checked evidence (EraGen.v / EraEven.v).
  **(H_LOOP rest)** `loop_step` at the entry sections not discharged
  in Loop.v: ESC entries with R ≥ 1278, modulo TAIL2_END10
  (the phase-8 cascade: the phase-7 range R ≤ 1276 was discharged
  in Phase 40, the phase-8 entry and stages A–C mechanised in
  Phase 41, and the era law at every even R ≥ 1278 reduced to
  the single statement CASCADE_LANDING in Phase 42 — its last
  two stages and the reduction proved in Grind10.v; the
  cascade's stages 1–3 then proved in the era regime in
  Phase 43 (Grind11.v), reducing the residual to
  CASCADE_STAGE4_BIG — the stage-4 boundary grind at
  M ≥ 1441 — via `CASCADE_LANDING_of` / `ESC_ITER_BIG8_43`;
  and the stage-4 grind's segments then mechanised in
  Phase 44 (Grind12.v: `GG_boundary` and SEG1–T4),
  reducing the residual to CASCADE_STAGE4_TAIL — the
  tail traversal at the bottom frame [] — via
  `CASCADE_STAGE4_BIG_of` / `ESC_ITER_BIG8_44`;
  the tail then mechanised at the era slice in
  Phase 45 (Grind13.v: TAIL_LAYER0 / TAIL_LAYER1 /
  TAIL2_CLEAN), reducing the residual to TAIL2_BIG —
  the layer-2 residue totality at one fixed state,
  vM ≥ 1653 — via `TAIL_ERA_of` / `ESC_ITER_BIG8_45`;
  and the TAIL2_BIG descent mechanised in Phase 46
  (Grind14.v: `DIPGRIND`, `DESCENT46`, `END46_*`),
  proving TAIL2_BIG for vM ≤ 5365 and reducing the
  residual to TAIL2_END — the END-state totality at
  k = vM − 1652 ≥ 3714 — via `TAIL2_BIG_of` /
  `ESC_ITER_BIG8_46`;
  and the END re-descent mechanised in Phase 47
  (Grind15.v: `END47_FRONT`, `CASCADE47`,
  `END47_TO_TOP`, `TOP47_2` / `TOP47_4` / `TOP47_6` /
  `TOP47_BAND`), proving TAIL2_END for the whole
  first k-band 3714 ≤ k ≤ 11142 and reducing the
  residual to TAIL2_END2 — the TOP-state totality
  at ρ = 2j, j ≥ 7430 (k ≥ 11143), one full cycle
  below the END state — via `TAIL2_END_of47` /
  `ESC_ITER_BIG8_47`;
  and the TOP second descent mechanised in Phase 48
  (Grind16.v: `CASCADE48`, `TOP48_TO_TOP2`,
  `TOP48_2` / `TOP48_4` / `TOP48_6` / `TOP48_BAND`),
  proving TAIL2_END2 for 7430 ≤ j ≤ 23730 and
  reducing the residual to TAIL2_END3 — the
  TOP2-state totality at r = 2j, j ≥ 16302
  (TOP parameter j ≥ 23731), one full cycle below
  the TOP state — via `TAIL2_END2_of48` /
  `ESC_ITER_BIG8_48`;
  and the TOP2 third descent mechanised in Phase 49
  (Grind17.v: `CASCADE49`, `TOP49_TO_TOP3`,
  `TOP49_2` / `TOP49_4` / `TOP49_6` / `TOP49_BAND`),
  proving TAIL2_END3 for 16302 ≤ j ≤ 48906 and
  reducing the residual to TAIL2_END4 — the
  TOP3-state totality at r3 = 2j, j ≥ 32606
  (TOP2 parameter j ≥ 48907), one full cycle below
  the TOP2 state — via `TAIL2_END3_of49` /
  `ESC_ITER_BIG8_49`;
  and the TOP3 fourth descent mechanised in Phase 50
  (Grind18.v: `CASCADE50`, `TOP50_TO_TOP4`,
  `TOP50_2` / `TOP50_4` / `TOP50_6` / `TOP50_BAND`),
  proving TAIL2_END4 for 32606 ≤ j ≤ 99728 and
  reducing the residual to TAIL2_END5 — the
  TOP4-state totality at r4 = 2j, j ≥ 67124
  (TOP3 parameter j ≥ 99729), one full cycle below
  the TOP3 state — via `TAIL2_END4_of50` /
  `ESC_ITER_BIG8_50`;
  and the TOP4 fifth descent mechanised in Phase 51
  (Grind19.v: `CASCADE51`, `TOP51_TO_TOP5`,
  `TOP51_2` / `TOP51_4` / `TOP51_6` / `TOP51_BAND`),
  proving TAIL2_END5 for 67124 ≤ j ≤ 201372 and
  reducing the residual to TAIL2_END6 — the
  TOP5-state totality at r5 = 2j, j ≥ 134250
  (TOP4 parameter j ≥ 201373), one full cycle below
  the TOP4 state — via `TAIL2_END5_of51` /
  `ESC_ITER_BIG8_51`;
  and the TOP5 sixth descent mechanised in Phase 52
  (Grind20.v: `CASCADE52`, `TOP52_TO_TOP6`,
  `TOP52_2` / `TOP52_4` / `TOP52_6` / `TOP52_BAND`),
  proving TAIL2_END6 for 134250 ≤ j ≤ 457538 and
  reducing the residual to TAIL2_END7 — the
  TOP6-state totality at r6 = 2j, j ≥ 323290
  (TOP5 parameter j ≥ 457539), one full cycle below
  the TOP5 state — via `TAIL2_END6_of52` /
  `ESC_ITER_BIG8_52`;
  and the TOP6 seventh descent mechanised in Phase 53
  (Grind21.v: `CASCADE53`, `TOP53_TO_TOP7`,
  `TOP53_2` / `TOP53_4` / `TOP53_6` / `TOP53_BAND`),
  proving TAIL2_END7 for 323290 ≤ j ≤ 969870 and
  reducing the residual to TAIL2_END8 — the
  TOP7-state totality at r7 = 2j, j ≥ 646582
  (TOP6 parameter j ≥ 969871), one full cycle below
  the TOP6 state — via `TAIL2_END7_of53` /
  `ESC_ITER_BIG8_53`;
  and the TOP7 eighth descent mechanised in Phase 54
  (Grind22.v: `CASCADE54`, `TOP54_TO_TOP8`,
  `TOP54_2` / `TOP54_4` / `TOP54_6` / `TOP54_BAND`),
  proving TAIL2_END8 for 646582 ≤ j ≤ 2072506 and
  reducing the residual to TAIL2_END9 — the
  TOP8-state totality at r8 = 2j, j ≥ 1425926
  (TOP7 parameter j ≥ 2072507), one full cycle below
  the TOP7 state — via `TAIL2_END8_of54` /
  `ESC_ITER_BIG8_54`;
  and the TOP8 ninth descent mechanised in Phase 55
  (Grind23.v: `CASCADE55`, `TOP55_TO_TOP9`,
  `TOP55_2` / `TOP55_4` / `TOP55_6` / `TOP55_BAND`),
  proving TAIL2_END9 for 1425926 ≤ j ≤ 4277778 and
  reducing the residual to TAIL2_END10 — the
  TOP9-state totality at r9 = 2j, j ≥ 2851854
  (TOP8 parameter j ≥ 4277779), one full cycle below
  the TOP8 state — via `TAIL2_END9_of55` /
  `ESC_ITER_BIG8_55`;
  and the TOP9 tenth descent mechanised in Phase 56
  (Grind24.v: `CASCADE56`, `TOP56_TO_TOP10`,
  `TOP56_2` / `TOP56_4` / `TOP56_6` / `TOP56_BAND`),
  proving TAIL2_END10 for 2851854 ≤ j ≤ 8789330 and
  reducing the residual to TAIL2_END11 — the
  TOP10-state totality at r10 = 2j, j ≥ 5937478
  (TOP9 parameter j ≥ 8789331), one full cycle below
  the TOP9 state — via `TAIL2_END10_of56` /
  `ESC_ITER_BIG8_56`;
  and the TOP10 eleventh descent mechanised in Phase 57
  (Grind25.v: `CASCADE57`, `TOP57_TO_TOP11`,
  `TOP57_2` / `TOP57_4` / `TOP57_6` / `TOP57_BAND`),
  proving TAIL2_END11 for 5937478 ≤ j ≤ 17812434 and
  reducing the residual to TAIL2_END12 — the
  TOP11-state totality at r11 = 2j, j ≥ 11874958
  (TOP10 parameter j ≥ 17812435), one full cycle below
  the TOP10 state — via `TAIL2_END11_of57` /
  `ESC_ITER_BIG8_57`;
  and the TOP11 twelfth descent mechanised in Phase 58
  (Grind26.v + Grind26a–g.v: `CASCADE58`,
  `TOP58_TO_TOP12`,
  `TOP58_2` / `TOP58_4` / `TOP58_6` / `TOP58_BAND`),
  proving TAIL2_END12 for 11874958 ≤ j ≤ 41278052 and
  reducing the residual to TAIL2_END13 — the
  TOP12-state totality at r12 = 2j, j ≥ 29403096
  (TOP11 parameter j ≥ 41278053), one full cycle below
  the TOP11 state — via `TAIL2_END12_of58` /
  `ESC_ITER_BIG8_58`;
  and the TOP12 thirteenth descent mechanised in Phase 59
  (Grind27.v + Grind27a–o.v + Grind27b–g.v: `CASCADE59`,
  `TOP59_TO_TOP13`,
  `TOP59_2` / `TOP59_4` / `TOP59_6` / `TOP59_BAND`),
  proving TAIL2_END13 for 29403096 ≤ j ≤ 88209288 and
  reducing the residual to TAIL2_END14 — the
  TOP13-state totality at r13 = 2j, j ≥ 58806194
  (TOP12 parameter j ≥ 88209289), one full cycle below
  the TOP12 state — via `TAIL2_END13_of59` /
  `ESC_ITER_BIG8_59`;
  and the TOP13 fourteenth descent mechanised in Phase 60
  (Grind28.v + Grind28a–am.v + Grind28ag–al.v +
  Grind28l–p.v: `CASCADE60`,
  `TOP60_TO_TOP14`,
  `TOP60_2` / `TOP60_4` / `TOP60_6` / `TOP60_BAND`),
  proving TAIL2_END14 for 58806194 ≤ j ≤ 194791432 and
  reducing the residual to TAIL2_END15 — the
  TOP14-state totality at r14 = 2j, j ≥ 135985240
  (TOP13 parameter j ≥ 194791433), one full cycle below
  the TOP13 state — via `TAIL2_END14_of60` /
  `ESC_ITER_BIG8_60`;
  the second
  re-basing R ≤ 114 was discharged in Phase 33,
  the third, R ≤ 268, in Phase 37, and the phase-6 range
  R ≤ 602 in Phase 38), settled entries at entryP B2 with
  B2 ≥ 37 (beyond the frame-16 era laws of both parities,
  fenced in EraGen.v / EraEven.v; the settled range
  3 ≤ B2 ≤ 36 is fully discharged — odd in Phase 35,
  even in Phase 39), and
  entry sections over ESC-era landing
  prefixes `0 1^(a+1) ++ enc pb` (iterations ≥ 3: PASS already
  covers their pass; their re-formation is the two-block stage 3
  at a general far block — STAGE3 is proved for abstract tails Q
  but at the entryP-shaped near block — composed with ERA_GEN's
  canonical grind on its proved domain). With the third
  re-basing and the remaining ERA_GEN-domain instances
  discharged (H_STD was discharged in Phase 34, ERA_GEN on
  its domain in Phase 35),
  `NONHALT_FROM_R` becomes unconditional from `cfg_R`;
  the blank-tape → R segment (#1–#5) would remain.
- **#19 deviations — step lists DONE (Phase 28, Dev.v); G″ endpoint
  induction and ESC-era law DONE for R ≤ 10 (Phase 29, Grind2.v).**
  Obligations (a)–(c) of Phase 28 are discharged in the regime the
  ESC trajectory uses (see the Grind2.v section above): the clean
  G″ endpoint holds for all frames under the floor (`GG_clean`),
  the deviated boundary grind is a proved induction
  (`hGRIND_dev`), the invariant is threaded (`hstepsP` chains) and
  the Predecessor obligations are discharged (`PRED_inv`,
  `PUSHX_only`), and `ESC_ERA_LAW` gives β_next = 2β + 4 for
  R ∈ {2, 4, 6, 8, 10}. **`REBASE` — DONE (Phase 31, Grind3.v),
  with finding F-4.** The fence's source had g0 = 11; the grind's
  actual section after round 3 (deviated) and its TUP is
  `HC [] 4 12 2 ((R−10, 2) :: P) 1` — the fence's 11 is the s′′ of
  that TUP (phase21_model traces at R = 14, 18: the g0 = 11
  section never occurs, and its chain does not reach the target;
  the g0 = 12 chain reaches it, boundaries verified at
  R ∈ {12, 14, 16, 20, 22, 28, 38, 40}). The corrected segment is
  proved for every carried stack (`REBASE_core`, no hypotheses on
  the passenger pair u; `REBASE` for u ≥ 3), composed with
  `ESC_GRIND_BIG`; the ESC-era law now covers every even R ≤ 40
  (`ESC_ERA_LAW_31`). The fence's measured decomposition (one
  further PUSHX, three POPs, one TUP2 hTUP2_1 at the end) is
  confirmed and located: the PUSHX is `hGRIND_dev` 3's base step,
  the three POPs its closing spine. **The second re-basing —
  DONE for R ≤ 114 (Phase 33, Grind4.v), via route (a) at
  pb = [5].** Route (b) was reinterpreted: the Phase 29 model
  evidence (PUSHX = 0, min PUSH a = 3 at a₀ = 15) is literally
  true because the deviation at pb = [5] is PX2B5, not PUSHX —
  the re-based grind deviates exactly once (verified in the
  hstep simulator and in `phase21_model.py` traces at
  R₂ ∈ {30, 32, 34, 40, 52, 64}), so no dip-shallowness
  invariant can make the rounds clean; the deviated recursion
  had to be derived, and was: `hGRIND_dev5` (base case
  `hPX2B5`, two-case landing), `round13_dev5`, `pop3_12`,
  then for R₂ ≥ 32 the even-g0 grind `hGRIND_even` and the
  phase-3 rounds `rounds_from4` at a2 = 34 closing at
  R₃ ≤ 70, giving `ESC_ERA_LAW_33` and the combined
  `ESC_ERA_LAW_114` (every even R ≤ 114), and
  `ESC_ITER_114` in Loop.v. **The third re-basing
  (R ≥ 116) — dip bottoms DONE (Phase 36, Dev.v /
  Grind.v / Grind5.v); the endpoint DONE through
  R ≤ 268 (Phase 37, Grind6.v); the phase-6 range
  R ≤ 602 DONE (Phase 38, Grind7.v); the phase-7 range
  R ≤ 1276 DONE (Phase 40, Grind8.v); the phase-8 range
  R ≥ 1278 reduced to CASCADE_LANDING (Phase 42,
  Grind10.v), with the cascade's last two stages proved
  (CASCADE_STAGE4, CASCADE_POPFIN).**
  Phase 3's rounds at a2 = 34, pb = [20; 0] stay clean
  while the last round's `hGRIND` floor holds (round
  j = R₃/2 − 2 needs R₃/2 − 1 ≤ 34, i.e. R₃ ≤ 70). At
  R₃ = 72 (R₂ = 104, R = 116) the boundary grind
  g0 = 71 at a2 = 34 descends its 34-level spine to
  `HC [20; 0] 0 3 2 ((1, 2)^34 :: (2, 2) :: Pe) 1`.
  Phase 36 derived the dispatch there from the machine
  (not from the documents' pattern, per F-3/F-4): the
  new step list **`PX2A0`** (general b ≥ 5 at
  pb = [b; 0], cost b + 32, landing
  `HB [0] 3 1 2 ((b − 4, 2) :: (1, 1) :: (1, 2) ::
  (1, 2) :: P) G`), proved in Dev.v and added as
  `hstep` constructor `hPX2A0` with soundness;
  `PX2A0_dip34` (Grind5.v) is that step at the fence
  shape itself. The grind's unwind then runs the
  (16, 2) grind at (pb = [0], a2 = 3): its rounds 1–2
  are clean `grind_round`s, its boundary round 3 is the
  deviated grind at pb = [0] — **also closed in
  Phase 36**: the dip bottom `HC [0] 0 3 2` has the
  new step list **`PX2B0`** (20 steps, Dev.v,
  constructor `hPX2B0`), and the boundary grind is the
  proved induction **`hGRIND_dev0`** (Grind5.v,
  landing `HB [] (t + 1) 1 (2t + 7) P G`) — and its
  rounds 4–5 continue at pb = [] via `hGRIND_dev`.
  **The R ≥ 116 endpoint — DONE (Phase 37, Grind6.v).**
  As fenced, the deviated grind at pb = [20; 0] has no
  uniform landing (its base step `hPX2A0` consumes the
  prefix and leaves the residue pair (16, 2)), so the
  endpoint was assembled as an explicit merged unwind:
  `PHASE3_DEEP` (BIG2's prefix + 34 phase-3 rounds via
  `rounds_from4g` + the final TUP + `DEV20_DESCEND` 34
  + `hPX2A0` + `GRIND16_MID`, the (16, 2) grind at
  ([0], 3) over an arbitrary carried rest, closing in
  TRANS2_1 + `pop_chain_h_app`), and the finishes
  `ESC_TO_REGEN_116` (TAIL), `_118` (phase 4: TUP +
  hGRIND_even 35 + TRANS2_2 + pop_chain_h), `_120`
  (TUP + hGRIND_even 35 + TUP2_1 + TDN + TAIL) and
  `ESC_TO_REGEN_BIG3` (phase 5, 38 ≤ m ≤ 111: rounds
  at ([41; 14; 5], 74) + TUP + hGRIND (m − 38) +
  TAIL). Combined: `ESC_ERA_LAW_268` — the ESC-era
  law for **every even R ≤ 268** — and Loop.v's
  `ESC_ITER_268` discharges H_LOOP's ESC instances
  for 116 ≤ R ≤ 268. **The phase-6 range — closed
  in Phase 38 (Grind7.v).** Phase 5's final grind
  (t = m − 38 at frame 74, pb = [41; 14; 5]) reaches
  its floor at m = 112 (the hGRIND hypothesis
  m − 37 ≤ 74 fails): the grind's last round becomes
  a boundary (deviated) grind at the three-block
  prefix [41; 14; 5]. Phase 38 closed it: the
  boundary descent is the general `DIPDESC` (no
  floor hypothesis), the dip fires the existing
  `hPX2A`, and the continuation is `GRIND39_MID`,
  giving `ESC_ERA_LAW_602` — the ESC-era law for
  **every even R ≤ 602** — and Loop.v's
  `ESC_ITER_602` discharges H_LOOP's ESC instances
  for 270 ≤ R ≤ 602. **Remaining, fenced precisely —
  R ≥ 604 (m ≥ 279):** at the phase-6 finish's new
  frame ([110; 19; 0], 164) the rounds (count
  m − 115 ≤ 164) and the final grind (t = m − 115,
  floor t + 1 ≤ 164) both bind; the final grind at
  t = a2 would again be a DIPDESC descent whose dip
  at [110; 19; 0] fires hPX2A into a phase-7
  continuation — the same proof pattern one level
  deeper, not a uniform induction (see the
  general-induction verdict in the Phase 38 summary
  at the top of this file). The fenced TUP2
  stage-2 shape stays fenced (era-unreachable).
- **#1/#4/#5 S/S′ side**. The S(k) and S′(m) period inductions are
  word-level inductions of the same character as G′ (the human proofs
  are `proof-168016.md`, `sprime-phase2-proof.md`, `ud-proof.md`); #5 is
  the analytic evaluation at m = 132 on top of #4. No conceptual blocker;
  substantial formalisation work.
- **#2/#3**. Finite but ≈3.2×10⁹ / ≈5.15×10¹⁰ steps: kernel computation
  (`vm_compute`) is infeasible at these lengths. Viable routes: (a) the
  analytic cascade already used at human level for #2's break and #3's
  transient (formalise the cascade, not the steps); (b) a certified
  simulator (a verified fast executor with a reflection lemma). **No
  axioms will be introduced for these** — they stay stated goals here
  until one of the routes is carried out.

## Honest gaps and what remains

- The mechanisation now covers the **reduction core** (M1–M4), **every
  feasible finite segment**, **all five standard rules + REGEN** in the
  I⁺ frame, the **complete right-edge mirror system + entry**, the
  **token pass with the Cycle Lemma and the general exit** (#14/#15),
  **re-coordinatisation in full** (#16: stages 1 and 3 and the
  conditional composition, Phase 27; **stage 2 in general and the
  unconditional composition**, Phase 30, DiagPass.v), the
  **deviation-free era law** (#18: G′, s₁ = 2β_E + 31,
  β′ = 2β_E + 34), the **ESC pieces** (`POP2`, probe prefix), **all of
  #19's deviation step lists** (Phase 28, Dev.v), the **hybrid word
  model with soundness, the grind prefix reductions and the
  Predecessor case analysis** (Phase 28, Grind.v), and — Phase 29 —
  the **G″ endpoint induction in the clean and ESC regimes, the era
  stack invariant with the Predecessor discharge, and the ESC-era
  law β_next = 2β + 4 for R ≤ 10** (Grind2.v), and — Phase 31 —
  **`REBASE` and the ESC-era law for every even R ≤ 40**
  (Grind3.v), and — Phase 32 — the **cross-era loop assembly**
  (Loop.v): PASS, both era iterations as loop steps, the first
  two iterations composed in full, the ascending-loop engine,
  and `NONHALT_FROM_R`, and — Phase 33 — the **second
  re-basing and the ESC-era law for every even R ≤ 114**
  (Grind4.v: `hGRIND_dev5`, `hGRIND_even`, `ESC_ERA_LAW_114`;
  Loop.v: `ESC_ITER_114`), and — Phase 34 — the
  **standard-regime assembly** (Std.v: `STD_cycle`,
  `STD_cycles`, `STD_reach_entry`, `STD_chain`,
  `H_STD_proved`, `NONHALT_FROM_R_std`), and — Phase 35 — the
  **general-residue era law on its domain** (EraGen.v:
  `ERA_GEN_proved` for odd ρ ≤ 33; Loop.v:
  `SETTLED_ITER_GEN_odd`), and — Phase 36 — the **third
  re-basing's dip bottoms and the deviated grind at
  pb = [0]** (Dev.v: `PX2A0` — the [b; 0] dispatch,
  b ≥ 5 — and `PX2B0` — the [0] dispatch; Grind.v:
  constructors `hPX2A0` / `hPX2B0` with soundness;
  Grind5.v: `hGRIND_dev0`, `PX2A0_dip34`), and — Phase 39 —
  the **even-residue era law** (EraEven.v: `EVEN_GRIND`,
  `ERA_GEN_even` for even ρ ≤ 34; Loop.v:
  `SETTLED_ITER_GEN_even`). It does
  **not** yet give an
  unconditional Rocq proof of non-halting: `NONHALT_FROM_R`
  rested on the two explicit hypotheses H_STD and H_LOOP;
  **H_STD is discharged (Phase 34)**, and H_LOOP's
  undischarged instances are the general settled iteration
  at B2 ≥ 37 (beyond the frame-16 era laws of both
  parities, fenced in Phases 35/39), the ESC entries at R ≥ 604 (the
  phase-7 boundary grind; the third re-basing through
  R ≤ 268 was discharged in Phase 37 and the phase-6
  range through R ≤ 602 in Phase 38)
  and the iterations ≥ 3 re-formation at ESC landing
  prefixes; and the theorem starts at `cfg_R` — the S/S′
  inductions (#1/#4/#5) and #2/#3 (the blank-tape → R
  segment) are open, as itemised above. (**Phase 38**:
  the phase-6 range is now discharged through
  R ≤ 602 — Grind7.v's merged unwind and `ESC_ITER_602`;
  H_LOOP's ESC instances remain open only at R ≥ 604.
  **Phase 39**: the settled instances are now discharged
  for every 3 ≤ B2 ≤ 36 — odd in Phase 35, even in
  Phase 39; only B2 ≥ 37 remains. **Phase 46**: the ESC
  instances at R ≥ 1278 are discharged modulo
  TAIL2_END alone (Grind14.v: the TAIL2_BIG descent is
  a fixed DIPGRIND parse; TAIL2_BIG is proved for
  vM ≤ 5365, and the residual is the END totality at
  k ≥ 3714); the phase-8 chain CASCADE_LANDING →
  CASCADE_STAGE4_BIG → CASCADE_STAGE4_TAIL →
  TAIL2_BIG → TAIL2_END is fully mechanised.
  **Phase 47**: the ESC instances at R ≥ 1278 are
  discharged modulo TAIL2_END2 alone (Grind15.v:
  the END re-descent is a fixed parse, `CASCADE47`,
  at an arbitrary tail — not a return to END;
  TAIL2_END is proved for the whole first k-band
  3714 ≤ k ≤ 11142, and the residual is the TOP
  totality at ρ = 2j, j ≥ 7430); the chain now ends
  … → TAIL2_END → TAIL2_END2.)
  **Phase 48**: the ESC instances at R ≥ 1278 are
  discharged modulo TAIL2_END3 alone (Grind16.v:
  the TOP second descent is a fixed parse,
  `CASCADE48`, at an arbitrary tail; TAIL2_END2 is
  proved for 7430 ≤ j ≤ 23730, and the residual is
  the TOP2 totality at r = 2j, j ≥ 16302); the chain
  now ends … → TAIL2_END2 → TAIL2_END3.)
  **Phase 49**: the ESC instances at R ≥ 1278 are
  discharged modulo TAIL2_END4 alone (Grind17.v:
  the TOP2 third descent is a fixed parse,
  `CASCADE49`, at an arbitrary tail; TAIL2_END3 is
  proved for 16302 ≤ j ≤ 48906, and the residual is
  the TOP3 totality at r3 = 2j, j ≥ 32606); the chain
  now ends … → TAIL2_END3 → TAIL2_END4.)
  **Phase 50**: the ESC instances at R ≥ 1278 are
  discharged modulo TAIL2_END5 alone (Grind18.v:
  the TOP3 fourth descent is a fixed parse,
  `CASCADE50`, at an arbitrary tail; TAIL2_END4 is
  proved for 32606 ≤ j ≤ 99728, and the residual is
  the TOP4 totality at r4 = 2j, j ≥ 67124); the chain
  now ends … → TAIL2_END4 → TAIL2_END5.)
  **Phase 51**: the ESC instances at R ≥ 1278 are
  discharged modulo TAIL2_END6 alone (Grind19.v:
  the TOP4 fifth descent is a fixed parse,
  `CASCADE51`, at an arbitrary tail; TAIL2_END5 is
  proved for 67124 ≤ j ≤ 201372, and the residual is
  the TOP5 totality at r5 = 2j, j ≥ 134250); the chain
  now ends … → TAIL2_END5 → TAIL2_END6.)
  **Phase 52**: the ESC instances at R ≥ 1278 are
  discharged modulo TAIL2_END7 alone (Grind20.v:
  the TOP5 sixth descent is a fixed parse,
  `CASCADE52`, at an arbitrary tail; TAIL2_END6 is
  proved for 134250 ≤ j ≤ 457538, and the residual is
  the TOP6 totality at r6 = 2j, j ≥ 323290); the chain
  now ends … → TAIL2_END6 → TAIL2_END7. (Grind20.v's
  generated proof needed a compile-time fix-up for
  conversion stack overflows — the CASCADE52 chain
  split into four consecutive sub-lemmas, and
  eqb/vm numeral rewrites at the deepest
  conversions; no statement was affected.)
  **Phase 53**: the ESC instances at R ≥ 1278 are
  discharged modulo TAIL2_END8 alone (Grind21.v:
  the TOP6 seventh descent is a fixed parse,
  `CASCADE53`, at an arbitrary tail; TAIL2_END7 is
  proved for 323290 ≤ j ≤ 969870, and the residual is
  the TOP7 totality at r7 = 2j, j ≥ 646582); the chain
  now ends … → TAIL2_END7 → TAIL2_END8. (Grind21.v's
  proof needed a second-generation fix-up for
  conversion stack overflows — the cascade split
  into seven sub-lemmas from the start, and the
  numeral identities factored into standalone
  `NUM53a`–`r` lemmas; no statement was affected.)
  **Phase 54**: the ESC instances at R ≥ 1278 are
  discharged modulo TAIL2_END9 alone (Grind22.v:
  the TOP7 eighth descent is a fixed parse,
  `CASCADE54`, at an arbitrary tail; TAIL2_END8 is
  proved for 646582 ≤ j ≤ 2072506, and the residual is
  the TOP8 totality at r8 = 2j, j ≥ 1425926); the chain
  now ends … → TAIL2_END8 → TAIL2_END9. (Grind22.v's
  proof needed a third-generation fix-up for
  conversion stack overflows — the cascade split
  into five sub-lemmas from the start, the numeral
  identities factored into standalone
  `NUM54a`–`r` / `NUM54X1`–`X4` lemmas, the
  repeat-list identity factored as `REP54a`, and
  the primitive constructors emitted as fully
  explicit exact terms; no statement was affected.)
  **Phase 55**: the ESC instances at R ≥ 1278 are
  discharged modulo TAIL2_END10 alone (Grind23.v:
  the TOP8 ninth descent is a fixed parse,
  `CASCADE55`, at an arbitrary tail; TAIL2_END9 is
  proved for 1425926 ≤ j ≤ 4277778, and the residual is
  the TOP9 totality at r9 = 2j, j ≥ 2851854); the chain
  now ends … → TAIL2_END9 → TAIL2_END10. (Grind23.v's
  proof needed a fourth-generation fix-up for a
  conversion stack overflow — the cascade split
  into four sub-lemmas from the start, the numeral
  identities factored into standalone
  `NUM55a`–`u3` / `NUM55X1`–`X9` lemmas, the
  repeat-list identity factored as `REP55a`, the
  primitive constructors emitted as fully explicit
  exact terms, and one S-form restatement in
  `TOP55_4`; no statement was affected.)
  **Phase 56**: the ESC instances at R ≥ 1278 are
  discharged modulo TAIL2_END11 alone (Grind24.v:
  the TOP9 tenth descent is a fixed parse,
  `CASCADE56`, at an arbitrary tail; TAIL2_END10 is
  proved for 2851854 ≤ j ≤ 8789330, and the residual is
  the TOP10 totality at r10 = 2j, j ≥ 5937478); the chain
  now ends … → TAIL2_END10 → TAIL2_END11. (Grind24.v's
  proof applied the Phase 52–55 fix-ups from the
  start — the cascade split into twenty-three
  sub-lemmas, the numeral identities factored into
  standalone `NUM56a`–`n` / `NUM56X1`–`X48` lemmas,
  the repeat-list identities factored as
  `REP56a`–`c`, the primitive constructors emitted
  as fully explicit exact terms, and S-form
  restatements at every site with atoms ≥ 100000;
  one new threshold: S-form rewrite lemmas only
  apply to atoms ≥ 7426, the `of_num_uint`
  abstraction threshold; no statement was affected.)
  **Phase 57**: the ESC instances at R ≥ 1278 are
  discharged modulo TAIL2_END12 alone (Grind25.v:
  the TOP10 eleventh descent is a fixed parse,
  `CASCADE57`, at an arbitrary tail; TAIL2_END11 is
  proved for 5937478 ≤ j ≤ 17812434, and the residual is
  the TOP11 totality at r11 = 2j, j ≥ 11874958); the chain
  now ends … → TAIL2_END11 → TAIL2_END12. (Grind25.v's
  proof applied the Phase 52–56 fix-ups from the
  start — the cascade split into four sub-lemmas,
  the numeral identities factored into standalone
  `NUM57a`–`p` / `NUM57X1`–`X18` lemmas,
  the repeat-list identities factored as
  `REP57a`–`c`, closed side goals through
  `closearith`, and the front reusing Grind24.v's
  NUM56 identities verbatim; no conversion overflow
  occurred and no statement was affected. The
  hsim57 span-sliced walk queues did not complete —
  the front queue's walker crashed on a Phase 56
  function name and the canon/junk queues recorded
  no result; the classifier chains, finals and fence
  checks all pass, and the mechanisation does not
  depend on the queues.)
  **Phase 58**: the ESC instances at R ≥ 1278 are
  discharged modulo TAIL2_END13 alone (Grind26.v +
  Grind26a–g.v: the TOP11 twelfth descent is a
  fixed parse, `CASCADE58`, at an arbitrary tail;
  TAIL2_END12 is proved for
  11874958 ≤ j ≤ 41278052, and the residual is
  the TOP12 totality at r12 = 2j, j ≥ 29403096);
  the chain now ends … → TAIL2_END12 →
  TAIL2_END13. (Grind26.v's proof applied the
  Phase 52–57 fix-ups from the start and needed
  three new ones, all recorded in the Phase 58
  fix-up note: the cascade split across eight
  files after the host's memory ceiling made the
  single file and the two-file split
  un-compilable, the `hGRIND_even` side goals at
  14701544 discharged by VM-proved leb lemmas
  instead of `closearith`/`lia`, and the two
  largest closed identities factored into
  Grind26a.v. No statement was affected. The
  hsim58 span-sliced walk queues did not
  complete — canon-C01's first run was stopped
  for compiles before its first 50k-record
  checkpoint and the queues were relaunched
  after the rebuild; the classifier chains,
  finals and fence checks all pass, and the
  mechanisation does not depend on the queues.)
  **Phase 59**: the ESC instances at R ≥ 1278 are
  discharged modulo TAIL2_END14 alone (Grind27.v +
  Grind27a–o.v + Grind27b–g.v: the TOP12 thirteenth
  descent is a fixed parse, `CASCADE59`, at an
  arbitrary tail; TAIL2_END13 is proved for
  29403096 ≤ j ≤ 88209288, and the residual is
  the TOP13 totality at r13 = 2j, j ≥ 58806194);
  the chain now ends … → TAIL2_END13 →
  TAIL2_END14. (Grind27.v's proof applied the
  Phase 52–58 fix-ups from the start and needed
  four new ones, all recorded in the Phase 59
  fix-up note: the 58.8M add/mul identities are
  unprovable by direct eqb/vm evaluation (the VM's
  non-tail-recursive add) and are proved by the
  split + ring-reshape pattern in tiny companion
  files, at most two such identities per file;
  kernel conversion on ~10^5 atoms is
  value-dependent (S 308089 = 308090 stack-
  overflows, S 308524 = 308525 converts), and the
  generator's plain-hGRIND and hGRIND_even
  branches were patched to factor every arithmetic
  form they apply. No statement was affected. No
  span-sliced walk queues were built this phase —
  the Phase 58 queues' remainder is still open;
  the classifier chains, finals and fence checks
  all pass, and the mechanisation does not depend
  on the queues.)
  **Phase 60**: the ESC instances at R ≥ 1278 are
  discharged modulo TAIL2_END15 alone (Grind28.v +
  Grind28a–am.v + Grind28ag–al.v + Grind28l–p.v: the
  TOP13 fourteenth descent is a fixed parse,
  `CASCADE60`, at an arbitrary tail; TAIL2_END14 is
  proved for 58806194 ≤ j ≤ 194791432, and the residual
  is the TOP14 totality at r14 = 2j, j ≥ 135985240);
  the chain now ends … → TAIL2_END14 →
  TAIL2_END15. (Grind28's proof applied the
  Phase 52–59 fix-ups from the start and needed five
  new ones, all recorded in the Phase 60 fix-up note:
  the NUM59a split + ring-reshape pattern does not
  scale to 136M and the 136M identities are proved by
  (V − 1)-form S-identities or by div/mod
  decomposition at k = 2^20; closearith's lazy-leb
  fallback is a conversion bomb at ≥ ~9M
  first-argument scale and the affected premise is
  discharged by a VM-cast leb lemma; symbolic-stack
  `replace … by sec_eq` OOMs in context and is
  replaced by assert + `rewrite <-`; the cascade
  split tightens to seven files with segment s split
  into two one-lemma files. No statement was
  affected. No span-sliced walk queues were built
  this phase — the Phase 56/57/58 queues' remainders
  are still open; the classifier chains, finals and
  fence checks all pass, and the mechanisation does
  not depend on the queues.)
- Suggested next order: iterations ≥ 3 re-formation
  (incl. the settled instances at B2 ≥ 37, which would
  need the sub-frame edge-grind theory fenced in
  Phase 39) → S/S′ inductions
  and m = 132 (#1/#4/#5) → #2/#3 strategy. (The R ≥ 604
  phase-7 deviation remains available as a further
  finite extension of the Phase 38 pattern.)

## Files

- `rocq/TM.v` (478 lines) — framework, entry lemmas, M1–M4.
- `rocq/Configs.v` (40 lines) — concrete configs, generated by
  `rocq/gen_configs.py` from the documents' closed forms + simulator.
- `rocq/Finite.v` (195 lines) — canonical form, `seg_check`, the checks.
- `rocq/Sections.v` (452 lines) — sweeps, probe, the five standard rules
  (TDN/PUSH/POP-general/TUP/Stage A), blank-end forms and REGEN.
- `rocq/Mirror.v` (395 lines) — mirror frame over an abstract frozen
  prefix, ENTRY, the five mirror rules, RI parity preservation, tape
  corollaries.
- `rocq/TokenPass.v` (1388 lines) — cfg_sim transport machinery, the
  token-pass word model (phase/excursions/rounds/Ψ), the Suffix Lemma
  transports, the orbit recursion, the Cycle Lemma Γ, cycles 0–1, and
  the general exit (Phase 26).
- `rocq/DiagPass.v` (808 lines) — #16 stage 2: the diagonal token
  pass for every frozen prefix — the T₂ map `F2` and the source
  invariant `wok`, the Ψ transports (shift / T₁ / T₂), `fchain`,
  the descent orbit recursion `dorbit_cycle`, DESC, the walk
  (`rpop_chain`, `WALK`, `WALK_ITER`), and `DSTAGE2` (Phase 30).
- `rocq/Recoord.v` (437 lines) — #16: stage 1 (RPOP chain + RPROBE),
  stage 2 statement + kernel-verified instances (Phase 28: seven
  points), stage 3 (RPUSH escape + F-sweep), the conditional
  composition RECOORD2 (Phase 27), and (Phase 30) `STAGE2_proved` +
  `RECOORD2_uncond` discharging it via DiagPass.v.
- `rocq/Era.v` (376 lines) — #18: ENTRY_gen over abstract tails, the
  Grind Lemma G′ (endpoint form, strong induction), POP_CHAIN, and
  ERA_LAW (Phase 27).
- `rocq/EraGen.v` (221 lines) — #18: `ERA_GEN_proved`, the
  general-residue era law on its domain (odd ρ ≤ 33), by
  ERA_LAW's assembly at ρ = 2t + 1 (absorption `TDN` / `GRIND`
  at t − 1, `POP_CHAIN`, `REGEN`, the Stage-A era, `ENTRY_gen`)
  (Phase 35; the header carries a dated Phase 39 addendum on
  the two fences).
- `rocq/EraEven.v` (478 lines) — #18: the even-residue era
  law (Phase 39): `gPOP_CHAIN`, `gGRIND` (Lemma G′ over a
  general frame), `gROT2` (the gap-2 frame rotation),
  `ABS2`, `EVEN_GRIND` (the even absorption, floor k ≤ A),
  and `ERA_GEN_even` (even ρ = 2k + 2 ≤ 34, every m ≥ 1;
  β′ = 2m + 4 independent of ρ).
- `rocq/Esc.v` (301 lines) — #19 pieces: prefix-general TUP, POP2, and
  the probe prefix E1–E5 with its cfg_sim landing (Phase 27).
- `rocq/Dev.v` (436 lines) — #19: the deviation step lists (chain
  units, PUSHX, PX2A/PX2B, CGAP2, TUP2/TRANS2 chains, the TUP2 defect
  with the F-3-corrected landing) (Phase 28); Phase 36 additions:
  `PX2A0` (the [b; 0] dip bottom, b ≥ 5) and `PX2B0` (the [0] dip
  bottom).
- `rocq/Grind.v` (450 lines) — #19: frame-general step lists, the
  hybrid word model `hstep` + soundness, the grind prefix reductions,
  and the Predecessor case analysis (Phase 28); Phase 36 additions:
  constructors `hPX2A0` / `hPX2B0` with their soundness cases.
- `rocq/Grind2.v` (1265 lines) — #19: `hGRIND` / `hGRIND_dev`
  (clean and deviated Grind Lemma G′ at word level), the clean G″
  endpoint `GG_clean`, `ESC_GRIND_10`, the transfer tail and
  `ESC_TO_REGEN`, frame-general `REGEN_gen`, the era tail
  `ERA_TAIL`, the ESC-era law `ESC_ERA_LAW` (R ≤ 10), and the era
  stack invariant `grind_inv` with `PRED_inv` / `PUSHX_only` and
  the threaded `hstepsP` grind chains (Phase 29).
- `rocq/Grind3.v` (550 lines) — #19: `REBASE_core` / `REBASE` (the
  R ≥ 12 re-basing segment, from the F-4-corrected source),
  `ESC_GRIND_BIG`, the R = 12 / 14 / 2m + 16 grind endpoints, and
  `ESC_ERA_LAW_31` — the ESC-era law β_next = 2β + 4 for every
  even R ≤ 40 (Phase 31).
- `rocq/Grind4.v` (640 lines) — #19: the second re-basing
  (Phase 33): `hGRIND_dev5` / `hGRIND_dev5_0` (the deviated
  grind at pb = [5], base case `hPX2B5`), `round13_dev5`,
  `pop3_12`, `hGRIND_even` (the even-g0 grind),
  `rounds_from6` / `rounds_from4` (generalised round chains),
  the endpoints `ESC_TO_REGEN_42` / `ESC_TO_REGEN_44` /
  `ESC_TO_REGEN_BIG2`, `ESC_ERA_LAW_33` (42 ≤ R ≤ 114) and
  `ESC_ERA_LAW_114` — the ESC-era law β_next = 2β + 4 for
  every even R ≤ 114. The R ≥ 116 fence is stated in its
  header.
- `rocq/Grind5.v` (155 lines) — #19: the third re-basing
  (Phase 36): `hGRIND_dev0` (the deviated Grind Lemma G′
  at the boundary frame at pb = [0], base case
  `hPX2B0` + `hPOP`) and `PX2A0_dip34` (the R = 116 dip
  bottom step itself). The R ≥ 116 endpoint fence is
  stated in its header.
- `rocq/Grind6.v` (867 lines) — #19: the merged unwind
  (Phase 37): `rounds_from4g`, `pop_chain_h_app`,
  `DEV20_step` / `DEV20_DESCEND` (the [20; 0] descent),
  `GRIND16_A`–`E` / `GRIND16_MID` (the (16, 2) grind at
  ([0], 3) over a carried rest), `PHASE3_DEEP`, the
  endpoints `ESC_TO_REGEN_116` / `_118` / `_120` /
  `ESC_TO_REGEN_BIG3`, and `ESC_ERA_LAW_37` /
  `ESC_ERA_LAW_268` — the ESC-era law β_next = 2β + 4
  for every even R ≤ 268. The R ≥ 270 fence (phase-6
  boundary grind at pb = [41; 14; 5]) is stated in its
  header; it was discharged in Phase 38 (Grind7.v).
- `rocq/Grind7.v` (992 lines) — #19: the phase-6 merged
  unwind (Phase 38): the general boundary tools
  `LOOPN` (truncated grind loop) and `DIPDESC` (the
  t = a2 boundary descent, no floor hypothesis),
  `GRIND39_MID` (the ([5], 13) continuation grind),
  `TAIL2` (the TRANS2_2 tail), `PHASE6_PREFIX`,
  `PHASE6_TO_MID`, the endpoints `ESC_TO_REGEN_112` /
  `_113` / `_114` / `ESC_TO_REGEN_BIG6`, and
  `ESC_ERA_LAW_38` / `ESC_ERA_LAW_602` — the ESC-era
  law β_next = 2β + 4 for every even R ≤ 602. The
  R ≥ 604 fence (phase-7 boundary grind at the frame
  [110; 19; 0]) and the general-induction verdict are
  stated in its header.
- `rocq/Grind11.v` (604 lines) — #19: the cascade's
  stages 1–3 in the era regime (Phase 43): `pop12`,
  `GG_rounds_odd` / `GG_odd` (the odd-pair g0 = 1
  totality), `CASCADE_STAGE1`, `CASCADE_STAGE23` +
  `CASCADE_STAGE23_r2_4` / `CASCADE_STAGE23_r2_2`
  (the merged stage and its dispatch branches), the
  residual core `CASCADE_STAGE4_BIG` (the stage-4
  boundary grind, M ≥ 1441), `CASCADE_LANDING_of`
  (CASCADE_LANDING modulo CASCADE_STAGE4_BIG) and
  `ESC_ERA_LAW_43`. Pre-verification: `rocq/hsim43.py`.
- `rocq/Grind12.v` (537 lines) — #19: the stage-4
  boundary grind's segments and the tail core
  (Phase 44): `GG_rounds_part`, `GG_boundary` (the
  dip-aware rounds totality), `STAGE4_SEG1`,
  `STAGE4_SEG2`, `STAGE4_T1`, `STAGE4_T2`, `STAGE4_T3`,
  `STAGE4_T4`, the residual core `CASCADE_STAGE4_TAIL`
  (the tail traversal at the bottom frame),
  `CASCADE_STAGE4_BIG_of` (CASCADE_STAGE4_BIG modulo
  CASCADE_STAGE4_TAIL) and `ESC_ERA_LAW_44`.
  Pre-verification: `rocq/hsim44.py`.
- `rocq/Grind13.v` (565 lines) — #19: the stage-4
  tail at the era slice (Phase 45): `TAIL_LAYER0`,
  `TAIL_LAYER1`, `TAIL2_CLEAN` (the layer-2 residue,
  clean range vM ≤ 1652), the residual core
  `TAIL2_BIG` (the layer-2 residue totality at one
  fixed state, vM ≥ 1653), `TAIL2_ALL`, `TAIL_ERA_of`,
  `CASCADE_STAGE4_BIG_45` (CASCADE_STAGE4_BIG modulo
  TAIL2_BIG) and `ESC_ERA_LAW_45`.
  Pre-verification: `rocq/hsim45.py`.
- `rocq/Grind14.v` (730 lines) — #19: the TAIL2_BIG
  descent (Phase 46): arithmetic-form step wrappers
  (`sTUP`, `sPUSH`, `sTDN`, `sPOP1`, `sTUP2_1`,
  `sTRANS2_1`), `DIPGRIND` (the boundary rounds at a
  general counter), `CLEANG_odd` / `CLEANG_even`
  (the clean grinds at counter 3), the descent
  stacks `PXs` / `W1s` / `W2s`, `TAIL2_FRONT`,
  `DESCENT46` (the descent px → END, uniform in
  (k, β)), `END46_1` / `END46_2` / `END46_3` /
  `END46_big` (the END state closed for k ≤ 3713),
  the residual core `TAIL2_END` (the END totality,
  k ≥ 3714), `TAIL2_BIG_of` (TAIL2_BIG modulo
  TAIL2_END; proved for vM ≤ 5365) and
  `ESC_ERA_LAW_46`. Pre-verification:
  `rocq/hsim46.py`.
- `rocq/Grind15.v` (1303 lines) — #19: the END
  re-descent (Phase 47): `END47_FRONT`, `CASCADE47`
  (the 34-segment fixed parse at an arbitrary tail),
  `END47_TO_TOP`, `TOP47_2` / `TOP47_4` / `TOP47_6` /
  `TOP47_BAND` (the TOP closings: ρ = 2, 4, 6 and
  band 1, ρ ≤ 14858), the residual core `TAIL2_END2`
  (the TOP totality, ρ = 2j, j ≥ 7430),
  `TAIL2_END_of47` (TAIL2_END modulo TAIL2_END2;
  proved for 3714 ≤ k ≤ 11142) and
  `ESC_ERA_LAW_47`. Pre-verification:
  `rocq/hsim47.py`.
- `rocq/Grind16.v` (986 lines) — #19: the TOP
  second descent (Phase 48): `CASCADE48`
  (the 24-segment fixed parse at an arbitrary tail),
  `TOP48_TO_TOP2`, `TOP48_2` / `TOP48_4` / `TOP48_6` /
  `TOP48_BAND` (the TOP2 closings: r = 2, 4, 6 and
  band 2, r ≤ 32602), the residual core `TAIL2_END3`
  (the TOP2 totality, r = 2j, j ≥ 16302),
  `TAIL2_END2_of48` (TAIL2_END2 modulo TAIL2_END3;
  proved for 7430 ≤ j ≤ 23730) and
  `ESC_ERA_LAW_48`. Pre-verification:
  `rocq/hsim48.py`.
- `rocq/Grind17.v` (2068 lines) — #19: the TOP2
  third descent (Phase 49): `CASCADE49`
  (the 47-segment fixed parse at an arbitrary tail),
  `TOP49_TO_TOP3`, `TOP49_2` / `TOP49_4` / `TOP49_6` /
  `TOP49_BAND` (the TOP3 closings: r3 = 2, 4, 6 and
  band 3, r3 ≤ 65210), the residual core `TAIL2_END4`
  (the TOP3 totality, r3 = 2j, j ≥ 32606),
  `TAIL2_END3_of49` (TAIL2_END3 modulo TAIL2_END4;
  proved for 16302 ≤ j ≤ 48906) and
  `ESC_ERA_LAW_49`. Pre-verification:
  `rocq/hsim49.py`.
- `rocq/Grind18.v` (1333 lines) — #19: the TOP3
  fourth descent (Phase 50): `CASCADE50`
  (the 64-segment fixed parse at an arbitrary tail),
  `TOP50_TO_TOP4`, `TOP50_2` / `TOP50_4` / `TOP50_6` /
  `TOP50_BAND` (the TOP4 closings: r4 = 2, 4, 6 and
  band 4, r4 ≤ 134246), the residual core `TAIL2_END5`
  (the TOP4 totality, r4 = 2j, j ≥ 67124),
  `TAIL2_END4_of50` (TAIL2_END4 modulo TAIL2_END5;
  proved for 32606 ≤ j ≤ 99728) and
  `ESC_ERA_LAW_50`. Pre-verification:
  `rocq/hsim50.py`.
- `rocq/Grind19.v` (561 lines) — #19: the TOP4
  fifth descent (Phase 51): `CASCADE51`
  (the 12-segment fixed parse at an arbitrary tail),
  `TOP51_TO_TOP5`, `TOP51_2` / `TOP51_4` / `TOP51_6` /
  `TOP51_BAND` (the TOP5 closings: r5 = 2, 4, 6 and
  band 5, r5 ≤ 268498), the residual core `TAIL2_END6`
  (the TOP5 totality, r5 = 2j, j ≥ 134250),
  `TAIL2_END5_of51` (TAIL2_END5 modulo TAIL2_END6;
  proved for 67124 ≤ j ≤ 201372) and
  `ESC_ERA_LAW_51`. Pre-verification:
  `rocq/hsim51.py`.
- `rocq/Grind20.v` (1745 lines) — #19: the TOP5
  sixth descent (Phase 52): `CASCADE52`
  (the 227-step fixed parse at an arbitrary tail,
  proved as the composition of the consecutive
  sub-lemmas `CASCADE52a` / `CASCADE52b` /
  `CASCADE52c` / `CASCADE52d` — a conversion
  stack-overflow fix-up, see the Phase 52 narrative),
  `TOP52_TO_TOP6`, `TOP52_2` / `TOP52_4` / `TOP52_6` /
  `TOP52_BAND` (the TOP6 closings: r6 = 2, 4, 6 and
  band 6, r6 ≤ 646578), the residual core `TAIL2_END7`
  (the TOP6 totality, r6 = 2j, j ≥ 323290),
  `TAIL2_END6_of52` (TAIL2_END6 modulo TAIL2_END7;
  proved for 134250 ≤ j ≤ 457538) and
  `ESC_ERA_LAW_52`. Pre-verification:
  `rocq/hsim52.py`.
- `rocq/Grind21.v` (2424 lines) — #19: the TOP6
  seventh descent (Phase 53): `CASCADE53`
  (the 337-step fixed parse at an arbitrary tail,
  proved as the composition of the consecutive
  sub-lemmas `CASCADE53a`–`g` — split from the
  start, a conversion stack-overflow precaution,
  see the Phase 53 narrative), `TOP53_TO_TOP7`,
  `TOP53_2` / `TOP53_4` / `TOP53_6` / `TOP53_BAND`
  (the TOP7 closings: r7 = 2, 4, 6 and
  band 7, r7 ≤ 1293162), the residual core
  `TAIL2_END8` (the TOP7 totality, r7 = 2j,
  j ≥ 646582), `TAIL2_END7_of53` (TAIL2_END7
  modulo TAIL2_END8; proved for
  323290 ≤ j ≤ 969870), the numeral identities
  `NUM53a`–`r` and `ESC_ERA_LAW_53`.
  Pre-verification: `rocq/hsim53.py`.
- `rocq/Grind22.v` (1582 lines) — #19: the TOP7
  eighth descent (Phase 54): `CASCADE54`
  (the 176-step fixed parse at an arbitrary tail,
  proved as the composition of the consecutive
  sub-lemmas `CASCADE54a`–`e` — split from the
  start, a conversion stack-overflow precaution,
  see the Phase 54 narrative), `TOP54_TO_TOP8`,
  `TOP54_2` / `TOP54_4` / `TOP54_6` / `TOP54_BAND`
  (the TOP8 closings: r8 = 2, 4, 6 and
  band 8, r8 ≤ 2851850), the residual core
  `TAIL2_END9` (the TOP8 totality, r8 = 2j,
  j ≥ 1425926), `TAIL2_END8_of54` (TAIL2_END8
  modulo TAIL2_END9; proved for
  646582 ≤ j ≤ 2072506), the numeral identities
  `NUM54a`–`r`, `NUM54ss`, `REP54a`,
  `NUM54t1`–`t3`, `NUM54X1`–`X4` and
  `ESC_ERA_LAW_54`.
  Pre-verification: `rocq/hsim54.py`.
- `rocq/Grind23.v` (730 lines) — #19: the TOP8
  ninth descent (Phase 55): `CASCADE55`
  (the 17-step fixed parse at an arbitrary tail,
  proved as the composition of the consecutive
  sub-lemmas `CASCADE55a`–`d` — split from the
  start, a conversion stack-overflow precaution,
  see the Phase 55 narrative), `TOP55_TO_TOP9`,
  `TOP55_2` / `TOP55_4` / `TOP55_6` / `TOP55_BAND`
  (the TOP9 closings: r9 = 2, 4, 6 and
  band 9, r9 ≤ 5703706), the residual core
  `TAIL2_END10` (the TOP9 totality, r9 = 2j,
  j ≥ 2851854), `TAIL2_END9_of55` (TAIL2_END9
  modulo TAIL2_END10; proved for
  1425926 ≤ j ≤ 4277778), the numeral identities
  `NUM55a`–`k`, `NUM55m`, `NUM55n`, `NUM55u1`–`u3`,
  `NUM55ss`, `REP55a`, `NUM55t1`–`t3`,
  `NUM55X1`–`X9` and
  `ESC_ERA_LAW_55`.
  Pre-verification: `rocq/hsim55.py`.
- `rocq/Grind24.v` (5133 lines) — #19: the TOP9
  tenth descent (Phase 56): `CASCADE56`
  (the 799-step fixed parse at an arbitrary tail,
  proved as the composition of the consecutive
  sub-lemmas `CASCADE56a`–`w` — split from the
  start, a conversion stack-overflow precaution,
  see the Phase 56 narrative), `TOP56_TO_TOP10`,
  `TOP56_2` / `TOP56_4` / `TOP56_6` / `TOP56_BAND`
  (the TOP10 closings: r10 = 2, 4, 6 and
  band 10, r10 ≤ 11874954), the residual core
  `TAIL2_END11` (the TOP10 totality, r10 = 2j,
  j ≥ 5937478), `TAIL2_END10_of56` (TAIL2_END10
  modulo TAIL2_END11; proved for
  2851854 ≤ j ≤ 8789330), the numeral identities
  `NUM56a`–`k`, `NUM56m`, `NUM56n`, `NUM56ss`,
  `REP56a`–`c`, `NUM56t1`–`t7`, `NUM56tb1`–`tb3`,
  `NUM56tc1`–`tc3`, `NUM56X1`–`X48` and
  `ESC_ERA_LAW_56`.
  Pre-verification: `rocq/hsim56.py`.
- `rocq/Grind25.v` (691 lines) — #19: the TOP10
  eleventh descent (Phase 57): `CASCADE57`
  (the 17-step fixed parse at an arbitrary tail,
  proved as the composition of the consecutive
  sub-lemmas `CASCADE57a`–`d`), `TOP57_TO_TOP11`,
  `TOP57_2` / `TOP57_4` / `TOP57_6` / `TOP57_BAND`
  (the TOP11 closings: r11′ = 2, 4, 6 and
  band 11, r11′ ≤ 23749914), the residual core
  `TAIL2_END12` (the TOP11 totality, r11′ = 2j,
  j ≥ 11874958), `TAIL2_END11_of57` (TAIL2_END11
  modulo TAIL2_END12; proved for
  5937478 ≤ j ≤ 17812434), the numeral identities
  `NUM57a`–`p` (selected), `NUM57ssa` / `NUM57ssb`,
  `NUM57ta1`–`ta3`, `NUM57tb1`–`tb3`,
  `REP57a`–`c`, `NUM57X1`–`X18` and
  `ESC_ERA_LAW_57`.
  Pre-verification: `rocq/hsim57.py`.
- `rocq/Grind26.v` (2227 lines) — #19: the TOP11
  twelfth descent, part 1 (Phase 58): the cascade's
  first seven sub-lemmas `CASCADE58a`–`g` (steps
  1–336 of the 490-step fixed parse), the numeral
  identities `NUM58a`–`p` (selected), `NUM58X1`–`X48`
  and the repeat-list identities `REP58a`–`c`.
- `rocq/Grind26a.v` (26 lines) — #19: the Phase 58
  factored closed facts, each proved once by
  `Nat.eqb_eq` / `Nat.leb_le` + `vm_compute` in a
  fresh process: the CASCADE58r singleton
  identities `S58r1` / `S58r2`, the TOP11-front
  identities `S58f1`–`f3`, and the `hGRIND_even`
  14701544 side goals `S58g1` / `S58g2`.
- `rocq/Grind26b.v` (918 lines) — #19: the twelfth
  descent, part 2: `CASCADE58h`–`r` (steps 337–490)
  and the composition `CASCADE58` (the 490-step
  fixed parse at an arbitrary tail).
- `rocq/Grind26c.v` (111 lines) — #19:
  `TOP58_TO_TOP12`, the TOP11 front (TUP +
  `hGRIND_even` 5937475 + TUP2_1 + TDN + TUP onto
  GRIND12, then `DIPGRIND (11874954, 2(j − 11874957))`
  onto the DIP12 spine, then CASCADE58) landing at
  the TOP12 state.
- `rocq/Grind26d.v` (43 lines) — #19: `TOP58_2`
  (the r12′ = 2 closing: TRANS2_1 + CASCADE_POPFIN).
- `rocq/Grind26e.v` (57 lines) — #19: `TOP58_4`
  (the r12′ = 4 closing: TUP + `hGRIND_even`
  14701544 + TRANS2_2 + CASCADE_POPFIN).
- `rocq/Grind26f.v` (70 lines) — #19: `TOP58_6`
  (the r12′ = 6 closing: TUP + `hGRIND_even`
  14701544 + TUP2_1 + TDN + TRANS2_1 +
  CASCADE_POPFIN).
- `rocq/Grind26g.v` (186 lines) — #19: `TOP58_BAND`
  (band 12, 8 ≤ r12′ ≤ 58806190: TUP +
  `hGRIND_even` 14701544 + TUP2_1 + TDN + TUP onto
  GRIND13, closed by `CLEANG_even` at counter
  29403092), the residual core `TAIL2_END13` (the
  TOP12 totality, r12 = 2j, j ≥ 29403096),
  `TAIL2_END12_of58` (TAIL2_END12 modulo
  TAIL2_END13; proved for
  11874958 ≤ j ≤ 41278052) and `ESC_ERA_LAW_58`.
  Pre-verification: `rocq/hsim58.py`.
- `rocq/Grind27a.v` (32 lines) — #19: the Phase 59
  factored closed facts I, each proved once by
  `Nat.eqb_eq` / `Nat.leb_le` + `vm_compute` in a
  fresh process: the TOP12-front identities
  `S59f1`–`f3`, the `sTUP` side goal `S59g0`
  (2 ≤ 29403093) and the `DIPGRIND` side goal
  `S59a1` (1 ≤ 29403092).
- `rocq/Grind27h.v` (25 lines) — #19: the Phase 59
  factored closed facts II: the `hGRIND_even`
  29403093 side goals `S59g1` / `S59g2`, the
  `sTUP` side goal `S59h0` (2 ≤ 58806191), and
  `NUM59b` (34304475 = S 34304474) / `NUM59e`
  (58806191 = S 58806190).
- `rocq/Grind27i.v` (18 lines) — #19: the Phase 59
  factored closed facts III: the CASCADE59r/s
  singleton split identities `S59rs1`–`rs3` and
  `S59ru1`.
- `rocq/Grind27j.v` (26 lines) — #19: `NUM59a`
  (58806190 = 2 * 29403093 + 4), proved by the
  split + ring-reshape pattern (the addend split
  29403093 = 14701546 + 14701547 by eqb/vm, the
  generic ring identity over variables, then a
  right-associated sum by eqb/vm) — direct
  eqb/vm evaluation of the unsplit form OOMs.
- `rocq/Grind27k.v` (14 lines) — #19: `NUM59f`
  (58806192 = S (S 58806190)) and `NUM59g`
  (34304476 = S 34304475).
- `rocq/Grind27l.v` (12 lines) — #19: `NUM59h`
  (58806190 = 58806191 − 1) and `NUM59i`
  (58806190 = S 58806189).
- `rocq/Grind27m.v` (13 lines) — #19: `NUM59j`
  (58806191 = S (S 58806189)) and `NUM59k`
  (58806190 = 58806193 − 3).
- `rocq/Grind27n.v` (12 lines) — #19: `NUM59m`
  (58806194 = S 58806193) and `NUM59n`
  (58806192 = S 58806191).
- `rocq/Grind27o.v` (22 lines) — #19: `S59ru2`
  (58806191 = 3 + 2 * 29403094, by the split +
  ring-reshape pattern) and `S59ru3`.
- `rocq/Grind27.v` (2466 lines) — #19: the TOP12
  thirteenth descent, part 1 (Phase 59): the
  cascade's first ten sub-lemmas `CASCADE59a`–`j`
  (steps 1–383 of the 586-step fixed parse), the
  numeral identities `NUM59X1`–`X70` and the
  repeat-list identities `REP59a`–`d`.
- `rocq/Grind27b.v` (1266 lines) — #19: the
  thirteenth descent, part 2: `CASCADE59k`–`u`
  (steps 384–586) and the composition `CASCADE59`
  (the 586-step fixed parse at an arbitrary tail).
- `rocq/Grind27c.v` (117 lines) — #19:
  `TOP59_TO_TOP13`, the TOP12 front (TUP +
  `hGRIND_even` 14701544 + TUP2_1 + TDN + TUP onto
  GRIND13, then `DIPGRIND (29403092, 2(j − 29403095))`
  onto the DIP13 spine, then CASCADE59) landing at
  the TOP13 state.
- `rocq/Grind27d.v` (45 lines) — #19: `TOP59_2`
  (the r13′ = 2 closing: TRANS2_1 + CASCADE_POPFIN).
- `rocq/Grind27e.v` (61 lines) — #19: `TOP59_4`
  (the r13′ = 4 closing: TUP + `hGRIND_even`
  29403093 + TRANS2_2 + CASCADE_POPFIN).
- `rocq/Grind27f.v` (74 lines) — #19: `TOP59_6`
  (the r13′ = 6 closing: TUP + `hGRIND_even`
  29403093 + TUP2_1 + TDN + TRANS2_1 +
  CASCADE_POPFIN).
- `rocq/Grind27g.v` (189 lines) — #19: `TOP59_BAND`
  (band 13, 8 ≤ r13′ ≤ 117612386: TUP +
  `hGRIND_even` 29403093 + TUP2_1 + TDN + TUP onto
  GRIND14, closed by `CLEANG_even` at counter
  58806190), the residual core `TAIL2_END14` (the
  TOP13 totality, r13 = 2j, j ≥ 58806194),
  `TAIL2_END13_of59` (TAIL2_END13 modulo
  TAIL2_END14; proved for
  29403096 ≤ j ≤ 88209288) and `ESC_ERA_LAW_59`.
  Pre-verification: `rocq/hsim59.py`.
- `rocq/Grind28a.v` (33 lines) — #19: `S60f1`
  (58806193 = 58806194 − 1), `S60f2` / `S60f3`
  (the S-form offsets at 58806190), `S60a1`
  (1 ≤ 58806190) and `S60f4`
  (58806194 = S 58806193, by conversion-robust
  rewriting), VM-proved.
- `rocq/Grind28b.v` (17 lines) — #19: `S60g1`
  (1 ≤ 67992616) and `S60g2`
  (67992616 ≤ 74737817), by `Nat.leb_le` +
  `vm_compute`.
- `rocq/Grind28ae.v` (9 lines) — #19: `S60h0`
  (2 ≤ 135985237), by `Nat.leb_le` + `vm_compute`.
- `rocq/Grind28af.v` (9 lines) — #19: `NUM60b`
  (74737818 = S 74737817) by eqb.
- `rocq/Grind28ad.v` (11 lines) — #19: `NUM60g`
  (74737819 = S 74737818) by eqb.
- `rocq/Grind28q.v` (24 lines) — #19: `NUM60e′`
  (135985237 = S (135985237 − 1)), the (V − 1)-form
  S-identity via `Nat.sub_1_r` +
  `Nat.succ_pred_pos` + a single-chain `leb`.
- `rocq/Grind28r.v` (13 lines) — #19: `NUM60i′`
  (135985236 = S (135985236 − 1)), same route.
- `rocq/Grind28s.v` (17 lines) — #19: the div/mod
  halves of `NUM60n` at k = 2^20, VM-proved.
- `rocq/Grind28w.v` (19 lines) — #19: `NUM60n`
  (135985238 = S 135985237) by div/mod
  decomposition.
- `rocq/Grind28t.v` (11 lines) — #19: the div/mod
  halves of `NUM60m1` at k = 2^20, VM-proved.
- `rocq/Grind28x.v` (19 lines) — #19: `NUM60m1`
  (135985239 = S 135985238) by div/mod
  decomposition.
- `rocq/Grind28u.v` (11 lines) — #19: the div/mod
  halves of `NUM60m` at k = 2^20, VM-proved.
- `rocq/Grind28y.v` (20 lines) — #19: `NUM60m`
  (135985240 = S 135985239) by div/mod
  decomposition.
- `rocq/Grind28f.v` (12 lines) — #19: the div/mod
  halves of `NUM60h` at k = 2^20, VM-proved.
- `rocq/Grind28h.v` (20 lines) — #19: `NUM60h`
  (135985236 = 135985237 − 1) by div/mod
  decomposition.
- `rocq/Grind28g.v` (12 lines) — #19: the div/mod
  halves of `NUM60k` at k = 2^20, VM-proved.
- `rocq/Grind28z.v` (20 lines) — #19: `NUM60k`
  (135985236 = 135985239 − 3) by div/mod
  decomposition.
- `rocq/Grind28e.v` (12 lines) — #19: the div/mod
  halves of `NUM60f′` at k = 2^20, VM-proved.
- `rocq/Grind28k.v` (19 lines) — #19: `NUM60f′`
  (135985238 = S (S (135985237 − 1))) by div/mod
  decomposition.
- `rocq/Grind28v.v` (12 lines) — #19: the div/mod
  halves of `NUM60j′` at k = 2^20, VM-proved.
- `rocq/Grind28aa.v` (20 lines) — #19: `NUM60j′`
  (135985237 = S (S (135985236 − 1))) by div/mod
  decomposition.
- `rocq/Grind28d.v` (12 lines) — #19: the div/mod
  halves of `NUM60a` at k = 2^20, VM-proved.
- `rocq/Grind28ab.v` (41 lines) — #19: `NUM60a`
  (135985236 = 2 * 67992616 + 4) by div/mod
  decomposition with the sum side decomposed
  symbolically per summand.
- `rocq/Grind28i.v` (14 lines) — #19: the div/mod
  halves of `S60rv2` at k = 2^20, VM-proved, and
  `S60rv3` (2 ≤ 18372853).
- `rocq/Grind28ac.v` (39 lines) — #19: `S60rv2`
  (135985237 = 18372853 + 2 * 58806192) by div/mod
  decomposition with the sum side decomposed
  symbolically per summand.
- `rocq/Grind28c.v` (27 lines) — #19: the
  frame-split identities `S60rr1`–`S60rr3`,
  `S60rt1`–`S60rt3`, `S60rv1` of the factored
  final-pop steps, plain-proved.
- `rocq/Grind28am.v` (13 lines) — #19: `P660`
  (9186421 + 2 ≤ 15931624), the `CLEANG_odd`
  premise of CASCADE60 step 660, by the VM-cast
  `leb` route.
- `rocq/Grind28ag.v` (234 lines) — #19: the
  CASCADE60 prelude: the numeral identities
  `NUM60X1`–`X66` and the repeat-list identity
  `REP60`, proved once and used via plain
  `rewrite` (split into its own file: the prelude
  alone peaks ~4.8 GB).
- `rocq/Grind28.v` (1667 lines) — #19: the TOP13
  fourteenth descent, part 1 (Phase 60):
  `CASCADE60a`–`e` (steps 1–280 of the 663-step
  fixed parse).
- `rocq/Grind28ah.v` (1161 lines) — #19: the
  fourteenth descent, part 2: `CASCADE60f`–`j`
  (steps 281–483).
- `rocq/Grind28j.v` (1010 lines) — #19: the
  fourteenth descent, part 3: `CASCADE60k`–`q`
  (steps 484–653).
- `rocq/Grind28ai.v` (46 lines) — #19: the
  fourteenth descent, part 4: `CASCADE60r`
  (step 654, a factored big-pop singleton).
- `rocq/Grind28ak.v` (71 lines) — #19: the
  fourteenth descent, part 5: `CASCADE60s1`
  (steps 655–657; alone in its file — it peaks
  ~5.75 GB).
- `rocq/Grind28al.v` (68 lines) — #19: the
  fourteenth descent, part 6: `CASCADE60s2`
  (steps 658–660).
- `rocq/Grind28aj.v` (130 lines) — #19: the
  fourteenth descent, part 7: `CASCADE60t`–`v`
  (steps 661–663, factored singletons) and the
  composition `CASCADE60` (the 663-step fixed
  parse at an arbitrary tail).
- `rocq/Grind28l.v` (114 lines) — #19:
  `TOP60_TO_TOP14`, the TOP13 front onto GRIND14,
  the DIPGRIND (58806190, 2(j − 58806193)) landing
  on the DIP14 spine, then CASCADE60 onto the
  TOP14 state (the front reuses Grind27's
  `NUM59h` / `NUM59a` / `NUM59b` / `NUM59i` /
  `S59g1` / `S59g2` / `S59h0` verbatim).
- `rocq/Grind28m.v` (44 lines) — #19: `TOP60_2`
  (the TOP14 closing at r14′ = 2).
- `rocq/Grind28n.v` (61 lines) — #19: `TOP60_4`
  (the TOP14 closing at r14′ = 4).
- `rocq/Grind28o.v` (75 lines) — #19: `TOP60_6`
  (the TOP14 closing at r14′ = 6).
- `rocq/Grind28p.v` (196 lines) — #19: `TOP60_BAND`
  (band 14, 8 ≤ r14′ ≤ 271970478: TUP +
  `hGRIND_even` 67992616 + TUP2_1 + TDN + TUP onto
  GRIND15, closed by `CLEANG_even` at counter
  135985236), the residual core `TAIL2_END15` (the
  TOP14 totality, r14 = 2j, j ≥ 135985240),
  `TAIL2_END14_of60` (TAIL2_END14 modulo
  TAIL2_END15; proved for
  58806194 ≤ j ≤ 194791432) and `ESC_ERA_LAW_60`.
  Pre-verification: `rocq/hsim60.py`.
- `rocq/Loop.v` (2131 lines) — the cross-era loop assembly
  (Phase 32; `ESC_ITER_114` added Phase 33;
  `SETTLED_ITER_GEN_odd` added Phase 35; `ESC_ITER_268`
  added Phase 37; `ESC_ITER_602` added Phase 38;
  `SETTLED_ITER_GEN_even` added Phase 39; `ESC_ITER_1276`
  added Phase 40; `ESC_ITER_BIG8` added Phase 42;
  `ESC_ITER_BIG8_43` added Phase 43;
  `ESC_ITER_BIG8_44` added Phase 44;
  `ESC_ITER_BIG8_45` added Phase 45;
  `ESC_ITER_BIG8_46` added Phase 46;
  `ESC_ITER_BIG8_47` added Phase 47;
  `ESC_ITER_BIG8_48` added Phase 48;
  `ESC_ITER_BIG8_49` added Phase 49;
  `ESC_ITER_BIG8_50` added Phase 50;
  `ESC_ITER_BIG8_51` added Phase 51;
  `ESC_ITER_BIG8_52` added Phase 52;
  `ESC_ITER_BIG8_53` added Phase 53;
  `ESC_ITER_BIG8_54` added Phase 54;
  `ESC_ITER_BIG8_55` added Phase 55;
  `ESC_ITER_BIG8_56` added Phase 56;
  `ESC_ITER_BIG8_57` added Phase 57;
  `ESC_ITER_BIG8_58` added Phase 58;
  `ESC_ITER_BIG8_59` added Phase 59;
  `ESC_ITER_BIG8_60` added Phase 60):
  run-totality
  infrastructure (`run_trans_sim`, `total_transfer`),
  `entry_sec` / `loop_step`, `PASS`
  (exit + stages 1–2 for an arbitrary prefix), `esc_bridge`
  (the escape section over a single-block prefix is
  definitionally `esc_src`), `SETTLED_ITER` (B2 = 31),
  `SETTLED_ITER_GEN` (general B2, modulo the explicit
  hypothesis `ERA_GEN`; `ERA_LAW_GEN` is its ρ = 29 instance)
  and `SETTLED_ITER_GEN_odd` (odd B2 ≤ 35, unconditional via
  EraGen.v) and `SETTLED_ITER_GEN_even` (even
  4 ≤ B2 ≤ 36, unconditional via EraEven.v; β ↦ 2β + 4),
  `ESC_ITER` (β ↦ 2β + 4, R ≤ 40), `ESC_ITER_114`
  (β ↦ 2β + 4, every even R ≤ 114), `ESC_ITER_268`
  (β ↦ 2β + 4, every even R ≤ 268), `ESC_ITER_1276`
  (β ↦ 2β + 4, every even R ≤ 1276), `ESC_ITER_BIG8`
  (β ↦ 2β + 4, every even R ≥ 1278, modulo
  CASCADE_LANDING), `ESC_ITER_BIG8_43` (β ↦ 2β + 4,
  every even R ≥ 1278, modulo CASCADE_STAGE4_BIG),
  `ESC_ITER_BIG8_44` (β ↦ 2β + 4,
  every even R ≥ 1278, modulo CASCADE_STAGE4_TAIL),
  `ESC_ITER_BIG8_45` (β ↦ 2β + 4,
  every even R ≥ 1278, modulo TAIL2_BIG),
  `ESC_ITER_BIG8_46` (β ↦ 2β + 4,
  every even R ≥ 1278, modulo TAIL2_END),
  `ESC_ITER_BIG8_47` (β ↦ 2β + 4,
  every even R ≥ 1278, modulo TAIL2_END2),
  `ESC_ITER_BIG8_48` (β ↦ 2β + 4,
  every even R ≥ 1278, modulo TAIL2_END3),
  `ESC_ITER_BIG8_49` (β ↦ 2β + 4,
  every even R ≥ 1278, modulo TAIL2_END4),
  `ESC_ITER_BIG8_50` (β ↦ 2β + 4,
  every even R ≥ 1278, modulo TAIL2_END5),
  `ESC_ITER_BIG8_51` (β ↦ 2β + 4,
  every even R ≥ 1278, modulo TAIL2_END6),
  `ESC_ITER_BIG8_52` (β ↦ 2β + 4,
  every even R ≥ 1278, modulo TAIL2_END7),
  `ESC_ITER_BIG8_53` (β ↦ 2β + 4,
  every even R ≥ 1278, modulo TAIL2_END8),
  `ESC_ITER_BIG8_54` (β ↦ 2β + 4,
  every even R ≥ 1278, modulo TAIL2_END9),
  `ESC_ITER_BIG8_55` (β ↦ 2β + 4,
  every even R ≥ 1278, modulo TAIL2_END10),
  `ESC_ITER_BIG8_56` (β ↦ 2β + 4,
  every even R ≥ 1278, modulo TAIL2_END11),
  `ESC_ITER_BIG8_57` (β ↦ 2β + 4,
  every even R ≥ 1278, modulo TAIL2_END12),
  `ESC_ITER_BIG8_58` (β ↦ 2β + 4,
  every even R ≥ 1278, modulo TAIL2_END13),
  `TWO_ITERS` (the first
  two iterations composed: β ↦ 4n + 80), `loop_chain` /
  `LOOP_NONHALT` (the ascending-loop engine), and
  `NONHALT_FROM_R` (non-halting from `cfg_R` modulo the
  explicit hypotheses H_STD and H_LOOP).
- `rocq/Std.v` (202 lines) — the standard-regime assembly
  (Phase 34): `STD_cycle` (one grind/collapse cycle:
  `hGRIND t` + `hSTGA`), `STD_cycles` (the G-descent
  induction), `STD_reach_entry` (regime totality for
  empty-stack I-C-sections, G = 2k + 6 at frame ≥ k + 2),
  `STD_chain` (the trajectory chain from
  `HC [17] 95 1 2 [] 134` to `HB [17] 95 1 136 [] 2`),
  the definitional identifications `Isec_hcfg` and
  `final_entry_src`, `H_STD_proved` (H_STD discharged,
  (B2, n) = (96, 136)) and `NONHALT_FROM_R_std`
  (the headline assembly modulo H_LOOP only).
- `rocq/trace_rules.py`, `rocq/trace_recoord.py`, `rocq/trace_dev.py` —
  zipper traces used to fix the exact intermediate forms of the
  segment lemmas (the third covers the Phase 28 files; all match the
  documents, except the F-3 defect row noted above).
- `rocq/std_verify.py` — the Phase 34 pre-verification: a
  machine simulator with TM.v's exact step semantics checking
  the Std.v chain's macro boundaries from `cfg_Isec` and the
  end-to-end small instances (G0 ∈ {6, 8, 10}) through ENTRY.
- `rocq/era_gen_verify.py` — the Phase 35 pre-verification: a
  machine simulator with TM.v's exact step semantics checking
  the general-ρ era boundary sequences (positive instances
  ρ ∈ {1, 27, 29, 31, 33}; negative controls ρ ∈ {30, 35}).
- `rocq/era_even_verify.py` — the Phase 39 pre-verification:
  the even era's full boundary sequences with exact cost
  deltas (positive instances (ρ, m) ∈ {(2, 1), (2, 4),
  (4, 4), (6, 3), (10, 2), (28, 5), (30, 4), (34, 4)}; the
  absorption climb checked at (10, 2) and (30, 2)).
  ALL CHECKS PASS.
- `rocq/era_fence35_verify.py` — the Phase 39 fence evidence
  for ρ ≥ 35: the observed absorptions (ρ = 35: bsec 17 1 39;
  ρ = 37/39/41: rotation to (38|17), s = ρ − 33; ρ = 36:
  rotation to (37|17), s = 2) and the 60,000,000-step budget
  exhaustion at ρ = 38, 40 (~9 min runtime).
- `rocq/hsim36.py` — the Phase 36 pre-verification: a word-level
  `hstep` simulator (mirroring Grind.v, with the two new
  constructors) plus a machine section recogniser over
  `trace_dev.Z`; checks the PX2A0 / PX2B0 machine forms, the
  dev20(1) / dev20(2) word/machine boundary agreement, and the
  `hGRIND_dev0` / `hGRIND_dev` rule counts and landings.
- `rocq/hsim37.py` — the Phase 37 pre-verification: extends
  hsim36's word-level simulator; checks the GRIND16_TAIL
  word boundaries at (spine, β) ∈ {(0, 2), (2, 2), (3, 3),
  (5, 2)}, word/machine boundary agreement at (2, 2)
  (131 rules, 1,598 machine steps), DEV20_DESCEND
  boundaries at t = 1, 2, 3, a rounds_from4g analogue, and
  frame-10 analogues of the phase-4 / phase-5 finishes.
- `rocq/hsim38.py` — the Phase 38 pre-verification: extends
  hsim36's word-level simulator; checks the DIPDESC and
  LOOPN word boundaries at small parameters, the GRIND39
  word boundaries at (spine, β) ∈ {(0, 2), (2, 2), (3, 3)}
  (98,338 rules at spine 0), word/machine boundary
  agreement at (0, 2) (1,180,078 machine steps), shrunk
  analogues of the m = 113 / m = 114 / transitional / BIG6
  finishes, and the hPX2A dispatch at the phase-6 dip
  shape.
- `rocq/env.sh`, `rocq/coqcw` — toolchain wrapper (Coq 8.18.0).
