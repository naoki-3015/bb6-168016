(* ================================================================= *)
(*  Loop.v -- the cross-era loop assembly (Phase 32).                *)
(*                                                                   *)
(*  The human proof (168016-proof.md SS3-SS4, post-exit-analysis.md, *)
(*  phase19-derivations.md SS2-SS3, phase21-derivations.md) closes   *)
(*  the post-R dynamics into a single ascending loop:                *)
(*                                                                   *)
(*    right-edge entry section (beta)                                *)
(*      -> token pass + beta = 2 exit            (#14, #15)          *)
(*      -> re-coordinatisation                   (#16)               *)
(*      -> era in the single-block frame                             *)
(*         settled era:  beta' = 2 beta + 34     (#18, rho = 29)     *)
(*         ESC era:      beta' = 2 beta + 4      (#19)               *)
(*      -> right-edge entry section (beta'),  beta' > beta           *)
(*                                                                   *)
(*  This file composes the mechanised components into that loop:     *)
(*                                                                   *)
(*   - PASS: the exit + stage 1 + stage 2, for an ARBITRARY frozen   *)
(*     prefix (STAGE1_exit of Recoord.v composed with DSTAGE2 of     *)
(*     DiagPass.v), landing on the escape section.  The escape       *)
(*     section over a single-block prefix is DEFINITIONALLY          *)
(*     Esc.esc_src (Lemma esc_bridge), so the ESC era law applies    *)
(*     with no further step list.                                    *)
(*   - SETTLED_ITER: one full settled iteration at the trajectory's  *)
(*     two-block prefix entryP 31 (RECOORD2_uncond + ERA_LAW):       *)
(*     beta = n + 2  |->  beta' = 2n + 38, landing on an entry        *)
(*     section whose frozen prefix is the single block 0 1^(n+19).   *)
(*   - SETTLED_ITER_GEN: the same iteration at a general two-block   *)
(*     prefix entryP B2, conditional on ERA_GEN -- the general-      *)
(*     residue era law (human: phase19 SS2, s1 = rho + 2 beta_E + 2, *)
(*     beta' = rho + 2 beta_E + 5), mechanised only at rho = 29      *)
(*     (ERA_LAW; the rho = 29 instance in ERA_GEN shape is           *)
(*     ERA_LAW_GEN below).  beta = n + 2  |->  beta' = B2 + 2n + 7.  *)
(*   - SETTLED_ITER_GEN_odd (Phase 35): the same iteration with      *)
(*     ERA_GEN discharged on its proved domain (EraGen.v:           *)
(*     ERA_GEN_proved for odd rho <= 33) -- unconditional for odd    *)
(*     B2 with 3 <= B2 <= 35.                                      *)
(*   - SETTLED_ITER_GEN_even (Phase 39): the same iteration at an    *)
(*     even prefix, via EraEven.v's ERA_GEN_even (the even era       *)
(*     law: the absorption rotates at the residue pair's gap 2,      *)
(*     s1 = 2m + 1, beta' = 2 beta + 4 independent of B2) --          *)
(*     unconditional for even B2 with 4 <= B2 <= 36.  With the       *)
(*     odd case, the settled iteration is unconditional for every    *)
(*     B2 with 3 <= B2 <= 36; only B2 >= 37 remains conditional.     *)
(*   - ESC_ITER: one full ESC iteration at a single-block prefix     *)
(*     (PASS + esc_bridge + ESC_ERA_LAW_31 of Grind3.v):             *)
(*     beta  |->  beta' = 2 beta + 4, for the residue                *)
(*     R = L - 6 in ESC_ERA_LAW_31's range (every even R <= 40).     *)
(*   - ESC_ITER_114 (Phase 33): the same iteration via               *)
(*     ESC_ERA_LAW_114 of Grind4.v (the second re-basing):           *)
(*     beta  |->  beta' = 2 beta + 4 for every even R <= 114.        *)
(*   - ESC_ITER_268 (Phase 37): the same iteration via               *)
(*     ESC_ERA_LAW_268 of Grind6.v (the third re-basing's merged     *)
(*     unwind at R = 116 and the phase-4/5 continuations):           *)
(*     beta  |->  beta' = 2 beta + 4 for every even R <= 268.        *)
(*   - ESC_ITER_602 (Phase 38): the same iteration via               *)
(*     ESC_ERA_LAW_602 of Grind7.v (the phase-6 merged unwind:       *)
(*     DIPDESC at [41; 14; 5], hPX2A, GRIND39_MID and the new-frame   *)
(*     finishes): beta  |->  beta' = 2 beta + 4 for every even        *)
(*     R <= 602.                                                     *)
(*   - ESC_ITER_1276 (Phase 40): the same iteration via              *)
(*     ESC_ERA_LAW_1276 of Grind8.v (the phase-7 merged unwind:      *)
(*     DIPDESC at [110; 19; 0], hPX2A, GRIND108_MID and the          *)
(*     new-frame finishes): beta  |->  beta' = 2 beta + 4 for        *)
(*     every even R <= 1276.                                         *)
(*   - TWO_ITERS: the first two loop iterations composed from the    *)
(*     entry landing entry_tgt 30 n, for n = 2j + 3, j <= 12         *)
(*     (so iteration 2's residue R = n + 13 = 2j + 16 <= 40):        *)
(*     beta = n + 2  |->  beta'' = 4n + 80.  Fully proved.           *)
(*   - LOOP_NONHALT: the abstract ascending-loop engine.  Given      *)
(*     loop_step at every entry section with beta >= 4, the run      *)
(*     from any entry section is total (defined for all N), via      *)
(*     chains of strictly increasing length (loop_chain).            *)
(*   - NONHALT_FROM_R: the headline assembly.  From the record       *)
(*     configuration R (cfg_R), the formation segment to the first   *)
(*     I-section is Finite.v's kernel-verified 150 steps             *)
(*     (R_reaches_Isec); what remains open is stated as two          *)
(*     explicit hypotheses (never axioms, never admits):             *)
(*       (H_STD)  from the first I-section cfg_Isec, the standard    *)
(*                regime reaches cfg_sim of some entry landing       *)
(*                entry_tgt (B2 - 1) n with B2 >= 3, n >= 2 --       *)
(*                component #10's assembly (totality and I+          *)
(*                preservation of the five standard rules in the     *)
(*                wall frame) plus the G-descent to the w = [1],     *)
(*                G = 2 exit of #11; human-proved in                 *)
(*                bounce-derivation.md / reexpansion-derivation.md,  *)
(*                not yet mechanised;                              *)
(*       (H_LOOP) loop_step at every entry section with beta >= 4.   *)
(*     H_LOOP is DISCHARGED above for: settled entries entryP B2     *)
(*     at B2 = 31 (fully) and at general B2 -- unconditionally for   *)
(*     every 3 <= B2 <= 36 (odd B2 <= 35: SETTLED_ITER_GEN_odd,      *)
(*     Phase 35, via ERA_GEN_proved; even B2, 4 <= B2 <= 36:         *)
(*     SETTLED_ITER_GEN_even, Phase 39, via ERA_GEN_even),           *)
(*     conditionally on the unrestricted ERA_GEN for B2 >= 37;       *)
(*     ESC entries at single-block                                   *)
(*     prefixes with R <= 40 (fully, ESC_ITER) and with every even  *)
(*     R <= 114 (fully, ESC_ITER_114, Phase 33) and with every even  *)
(*     R <= 268 (fully, ESC_ITER_268, Phase 37) and with every even  *)
(*     R <= 602 (fully, ESC_ITER_602, Phase 38) and with every even  *)
(*     R <= 1276 (fully, ESC_ITER_1276, Phase 40) and with every    *)
(*     even R >= 1278 modulo Grind13.TAIL2_BIG (ESC_ITER_BIG8_45,   *)
(*     Phase 45: the phase-8 cascade reduced through               *)
(*     CASCADE_LANDING's stages 1-3 (Grind11.v, Phase 43), the      *)
(*     stage-4 boundary grind (Grind12.v, Phase 44) and the tail    *)
(*     at the era slice (Grind13.v): layers 0-1 and the layer-2     *)
(*     residue for vM <= 1652 are proved; the residual is the       *)
(*     layer-2 residue totality at the single fixed state           *)
(*     HB [243; 135; 35; 20; 0] 893 1 1651 for vM >= 1653) and      *)
(*     with every even R >= 1278 modulo Grind14.TAIL2_END           *)
(*     (ESC_ITER_BIG8_46, Phase 46: the descent from the PX2A       *)
(*     landing is a fixed four-level DIPGRIND parse (DESCENT46),    *)
(*     uniform in (k, beta); the END state it reaches closes for    *)
(*     k <= 3713 (CLEANG_even's floor 2k - 6 <= 2 * 3710), so       *)
(*     TAIL2_BIG is proved for vM <= 5365 and the residual is the   *)
(*     END totality at HB [317; 40; 14; 5] 2204 1 3711 for          *)
(*     k >= 3714 alone).  The                                      *)
(*     undischarged instances are exactly: ESC entries with         *)
(*     R >= 1278 modulo TAIL2_END,                                  *)
(*     settled entries at entryP B2 with B2 >= 37 (residues          *)
(*     beyond the frame-16 era laws of both parities, fenced in      *)
(*     EraGen.v / EraEven.v), and entry sections whose prefix is     *)
(*     an ESC-era                                                  *)
(*     landing form 0 1^(a+1) ++ enc pb (iterations >= 3: their      *)
(*     re-formation is the canonical two-block grind at general      *)
(*     residue -- ERA_GEN on its domain plus stage 3 at a general    *)
(*     far block).                                                   *)
(*                                                                   *)
(*  The theorem is stated from cfg_R: the blank-tape -> R segment    *)
(*  (components #1-#5) is not mechanised (see the status doc).       *)
(*  The #18 dip clause as a sequence statement is NOT used by this   *)
(*  assembly: ERA_LAW discharges GRIND's floor hypothesis directly   *)
(*  at every application, as recorded in Era.v.                      *)
(* ================================================================= *)

Require Import List Bool Arith Lia ZArith.
Import ListNotations.
Require Import TM Configs Finite Sections Mirror TokenPass DiagPass
               Recoord Era EraGen EraEven Esc Dev Grind Grind2 Grind3
               Grind4 Grind5 Grind6 Grind7 Grind8 Grind9 Grind10
               Grind11 Grind12 Grind13 Grind14 Grind15 Grind16
               Grind17 Grind18 Grind19 Grind20 Grind21 Grind22
               Grind23 Grind24 Grind25 Grind26 Grind26a Grind26b
               Grind26c Grind26d Grind26e Grind26f Grind26g
               Grind27a Grind27h Grind27i Grind27j Grind27k
               Grind27l Grind27m Grind27n Grind27o Grind27
               Grind27b Grind27c Grind27d Grind27e Grind27f
               Grind27g Grind28a Grind28b Grind28c Grind28d
               Grind28e Grind28f Grind28g Grind28h Grind28i
               Grind28k Grind28q Grind28r Grind28s Grind28t
               Grind28u Grind28v Grind28w Grind28x Grind28y
               Grind28z Grind28aa Grind28ab Grind28ac Grind28ad
               Grind28ae Grind28af Grind28ag Grind28ah Grind28
               Grind28ai Grind28aj Grind28ak Grind28al Grind28am
               Grind28j
               Grind28l
               Grind28m
               Grind28n
               Grind28o
               Grind28p Grind29p Grind30p Grind31p Grind32p Grind33p Grind34p
  Grind35p Grind36p Grind37p Grind38p Grind39p Grind40p Grind41p Grind42p Grind43p Grind44p Grind45p Grind46p Grind47p.

(* ----------------------------------------------------------------- *)
(* Part 0: run-totality infrastructure.                              *)
(* ----------------------------------------------------------------- *)

(* Composition of two runs across a cfg_sim step (the second run is  *)
(* stated at the clean form, the first lands cfg_sim to it).         *)
Lemma run_trans_sim : forall t1 t2 c1 c2 c3 d,
  run t1 c1 = Some c2 -> cfg_sim c2 c3 -> run t2 c3 = Some d ->
  exists d', run (t1 + t2) c1 = Some d' /\ cfg_sim d' d.
Proof.
  intros t1 t2 c1 c2 c3 d Hr1 Hs Hr2.
  destruct (run_sim_transfer t2 c2 c3 d Hs Hr2) as [d' [Hr Hd']].
  exists d'. split; [| exact Hd'].
  rewrite run_split. rewrite Hr1. exact Hr.
Qed.

(* If the run from s is total and c1 reaches a cfg_sim of s, the     *)
(* run from c1 is total.                                             *)
Lemma total_transfer : forall c0 c1 s t0,
  run t0 c0 = Some c1 -> cfg_sim c1 s ->
  (forall N, exists c, run N s = Some c) ->
  forall N, exists c, run N c0 = Some c.
Proof.
  intros c0 c1 s t0 Hr Hs Htot N.
  destruct (Htot N) as [cN HN].
  destruct (run_sim_transfer N c1 s cN Hs HN) as [cN' [HN' _]].
  assert (Hbig : run (N + t0) c0 = Some cN').
  { replace (N + t0) with (t0 + N) by lia.
    rewrite run_split. rewrite Hr. exact HN'. }
  rewrite run_split in Hbig.
  destruct (run N c0) as [c |] eqn:E; [exists c; reflexivity | discriminate].
Qed.

(* ----------------------------------------------------------------- *)
(* Part 1: entry sections and the loop step.                         *)
(* ----------------------------------------------------------------- *)

(* The right-edge entry section with entry parameter beta >= 2:      *)
(* the rcsec b2 argument is beta - 2, the word is the single pair    *)
(* (1, 2) -- Mirror.v's ENTRY landing form (ENTRY_tape, sim_entry).  *)
Definition entry_sec (P : list sym) (beta : nat) : config :=
  rcsec P (beta - 2) [(1, 2)].

(* One full loop iteration: a positive-length run from the entry     *)
(* section to cfg_sim of an entry section with strictly larger       *)
(* beta (hence strictly larger span: the entry section's beta        *)
(* block has length beta).                                           *)
Definition loop_step (P : list sym) (beta : nat) : Prop :=
  exists P' beta' t c, 1 <= t
    /\ run t (entry_sec P beta) = Some c
    /\ cfg_sim c (entry_sec P' beta')
    /\ beta < beta'.

(* ----------------------------------------------------------------- *)
(* Part 2: PASS -- exit + stage 1 + stage 2, arbitrary prefix.       *)
(* ----------------------------------------------------------------- *)

Lemma PASS : forall P K, 2 <= K -> exists c,
  run ((Tk K + 6) + (2*K*K + 13*K + 14) + Tk K)
      (rcsec P K ((1, 2) :: [])) = Some c
  /\ cfg_sim c (rcsec P 0 ((3, 2) :: repeat (1, 2) K)).
Proof.
  intros P K HK.
  destruct (STAGE1_exit P K HK) as [c1 [Hrun1 Hsim1]].
  destruct (DSTAGE2 P K HK) as [c2 [Hrun2 Hsim2]].
  destruct (run_sim_transfer _ _ _ _ Hsim1 Hrun2) as [c2' [Hr2' Hs2']].
  exists c2'. split.
  - rewrite run_split. rewrite Hrun1. exact Hr2'.
  - eapply cfg_sim_trans; eassumption.
Qed.

(* The escape section over a single-block prefix IS Esc.esc_src:     *)
(* both are mkCfg SC (0 :: 1^L) (1 1 0^3 1^2 (0 1^2)^m) -- the        *)
(* rcsec form's leading 1 1 is the beta block's last two cells.      *)
Lemma esc_bridge : forall L m,
  rcsec (false :: repeat true L) 0 ((3, 2) :: repeat (1, 2) m)
  = esc_src L m.
Proof. intros L m. reflexivity. Qed.

(* ----------------------------------------------------------------- *)
(* Part 3: the settled iteration.                                    *)
(* ----------------------------------------------------------------- *)

(* One settled iteration at the trajectory prefix entryP 31: the     *)
(* pass (inside RECOORD2_uncond) + the settled era (ERA_LAW at era   *)
(* parameter n + 2).  beta = n + 2  |->  beta' = 2n + 38 = 2 beta +   *)
(* 34, and the next entry prefix is the single block 0 1^(n+19).     *)
Lemma SETTLED_ITER : forall n, 2 <= n -> exists t c,
  run t (entry_sec (entryP 31) (n + 2)) = Some c
  /\ cfg_sim c (entry_sec (false :: repeat true (n + 19)) (2 * n + 38))
  /\ 1 <= t.
Proof.
  intros n Hn.
  assert (Hsrc : entry_sec (entryP 31) (n + 2)
                 = rcsec (entryP 31) n [(1, 2)]).
  { unfold entry_sec. replace (n + 2 - 2) with n by lia. reflexivity. }
  assert (Hsim : cfg_sim (rcsec (entryP 31) n [(1, 2)])
                         (entry_tgt 30 n)).
  { apply cfg_sim_sym. exact (sim_entry 30 n). }
  destruct (RECOORD2_uncond 31 n ltac:(lia) Hn) as [c1 [Hr1 Hs1]].
  destruct (run_sim_transfer _ _ _ _ Hsim Hr1) as [c1' [Hr1' Hs1']].
  assert (Hsim1 : cfg_sim c1' (csec 16 29 2 ((1, 1) :: repeat (1, 2) (S n)) 1))
    by (eapply cfg_sim_trans; eassumption).
  destruct (ERA_LAW (n + 2) ltac:(lia)) as [cost [c2 [Hr2 Hs2]]].
  replace (n + 2 - 1) with (S n) in Hr2 by lia.
  destruct (run_trans_sim _ _ _ _ _ _ Hr1' Hsim1 Hr2) as [c2' [Hr HsT]].
  assert (Hs : cfg_sim c2' (rcsec (false :: repeat true (n + 2 + 17) ++ [])
                                  (2 * (n + 2) + 32) [(1, 2)]))
    by (eapply cfg_sim_trans; eassumption).
  assert (Hfin : rcsec (false :: repeat true (n + 2 + 17) ++ [])
                       (2 * (n + 2) + 32) [(1, 2)]
                 = entry_sec (false :: repeat true (n + 19)) (2 * n + 38)).
  { unfold entry_sec.
    replace (n + 2 + 17) with (n + 19) by lia.
    replace (2 * (n + 2) + 32) with (2 * n + 36) by lia.
    replace (2 * n + 38 - 2) with (2 * n + 36) by lia.
    rewrite app_nil_r. reflexivity. }
  rewrite Hfin in Hs.
  rewrite <- Hsrc in Hr.
  eexists. exists c2'. split; [exact Hr |]. split; [exact Hs | lia].
Qed.

Lemma SETTLED_ITER_step : forall n, 2 <= n -> loop_step (entryP 31) (n + 2).
Proof.
  intros n Hn. destruct (SETTLED_ITER n Hn) as [t [c [Hr [Hs Ht]]]].
  unfold loop_step.
  exists (false :: repeat true (n + 19)), (2 * n + 38), t, c.
  split; [exact Ht |]. split; [exact Hr |]. split; [exact Hs | lia].
Qed.

(* The general-residue era law, in exactly ERA_LAW's shape with the  *)
(* residue rho as a parameter (human form, phase19 SS2:              *)
(* s1 = rho + 2 beta_E + 2, beta' = rho + 2 beta_E + 5, i.e. the      *)
(* landing's rcsec argument is rho + 2 beta_E + 3).  Mechanised      *)
(* at rho = 29 (ERA_LAW) in Phase 27, and -- Phase 35 -- at every    *)
(* odd rho <= 33 in EraGen.v (ERA_GEN_proved: the residue grind's    *)
(* floor at the fixed frame a2 = 16 and the Stage-A era's G parity   *)
(* bound the domain exactly; even rho and rho >= 35 are fenced       *)
(* there with machine-checked obstructions).  The unrestricted       *)
(* statement below remains as the explicit hypothesis of the         *)
(* conditional SETTLED_ITER_GEN; SETTLED_ITER_GEN_odd discharges     *)
(* the same iteration unconditionally on the proved domain.          *)
Definition ERA_GEN : Prop :=
  forall rho m, 1 <= m -> exists P' cost c,
    run cost (csec 16 rho 2 ((1, 1) :: repeat (1, 2) (m - 1)) 1) = Some c
    /\ cfg_sim c (rcsec P' (rho + 2 * m + 3) [(1, 2)]).

(* The rho = 29 instance of ERA_GEN's shape is ERA_LAW itself.       *)
Lemma ERA_LAW_GEN : forall m, 1 <= m -> exists P' cost c,
  run cost (csec 16 29 2 ((1, 1) :: repeat (1, 2) (m - 1)) 1) = Some c
  /\ cfg_sim c (rcsec P' (29 + 2 * m + 3) [(1, 2)]).
Proof.
  intros m Hm. destruct (ERA_LAW m Hm) as [cost [c [Hr Hs]]].
  exists (false :: repeat true (m + 17) ++ []), cost, c.
  split; [exact Hr |].
  replace (29 + 2 * m + 3) with (2 * m + 32) by lia. exact Hs.
Qed.

(* One settled iteration at a general two-block prefix entryP B2,    *)
(* conditional on ERA_GEN: beta = n + 2  |->  beta' = B2 + 2n + 7    *)
(* (= rho + 2 beta_E + 5 at rho = B2 - 2, beta_E = n + 2).           *)
Lemma SETTLED_ITER_GEN : ERA_GEN -> forall B2 n, 3 <= B2 -> 2 <= n ->
  exists P' t c,
    run t (entry_sec (entryP B2) (n + 2)) = Some c
    /\ cfg_sim c (entry_sec P' (B2 + 2 * n + 7))
    /\ 1 <= t.
Proof.
  intros Hgen B2 n HB2 Hn.
  assert (Hsrc : entry_sec (entryP B2) (n + 2)
                 = rcsec (entryP B2) n [(1, 2)]).
  { unfold entry_sec. replace (n + 2 - 2) with n by lia. reflexivity. }
  pose proof (sim_entry (B2 - 1) n) as Hse.
  replace (S (B2 - 1)) with B2 in Hse by lia.
  assert (Hsim : cfg_sim (rcsec (entryP B2) n [(1, 2)])
                         (entry_tgt (B2 - 1) n)).
  { apply cfg_sim_sym. exact Hse. }
  destruct (RECOORD2_uncond B2 n HB2 Hn) as [c1 [Hr1 Hs1]].
  destruct (run_sim_transfer _ _ _ _ Hsim Hr1) as [c1' [Hr1' Hs1']].
  assert (Hsim1 : cfg_sim c1'
    (csec 16 (B2 - 2) 2 ((1, 1) :: repeat (1, 2) (S n)) 1))
    by (eapply cfg_sim_trans; eassumption).
  destruct (Hgen (B2 - 2) (n + 2) ltac:(lia)) as [P' [cost [c2 [Hr2 Hs2]]]].
  replace (n + 2 - 1) with (S n) in Hr2 by lia.
  destruct (run_trans_sim _ _ _ _ _ _ Hr1' Hsim1 Hr2) as [c2' [Hr HsT]].
  assert (Hs : cfg_sim c2' (rcsec P' (B2 - 2 + 2 * (n + 2) + 3) [(1, 2)]))
    by (eapply cfg_sim_trans; eassumption).
  assert (Hfin : rcsec P' (B2 - 2 + 2 * (n + 2) + 3) [(1, 2)]
                 = entry_sec P' (B2 + 2 * n + 7)).
  { unfold entry_sec.
    replace (B2 - 2 + 2 * (n + 2) + 3) with (B2 + 2 * n + 5) by lia.
    replace (B2 + 2 * n + 7 - 2) with (B2 + 2 * n + 5) by lia.
    reflexivity. }
  rewrite Hfin in Hs.
  rewrite <- Hsrc in Hr.
  exists P'. eexists. exists c2'. split; [exact Hr |].
  split; [exact Hs | lia].
Qed.

Lemma SETTLED_ITER_GEN_step : ERA_GEN ->
  forall B2 n, 3 <= B2 -> 2 <= n -> loop_step (entryP B2) (n + 2).
Proof.
  intros Hgen B2 n HB2 Hn.
  destruct (SETTLED_ITER_GEN Hgen B2 n HB2 Hn) as [P' [t [c [Hr [Hs Ht]]]]].
  unfold loop_step.
  exists P', (B2 + 2 * n + 7), t, c.
  split; [exact Ht |]. split; [exact Hr |]. split; [exact Hs | lia].
Qed.

(* Phase 35: the same settled iteration at a general two-block       *)
(* prefix, UNCONDITIONAL on ERA_GEN's proved domain.  The residue    *)
(* is rho = B2 - 2; ERA_GEN_proved (EraGen.v) covers odd rho <= 33,  *)
(* i.e. B2 odd with 3 <= B2 <= 35 (B2 = 31, the trajectory's block,   *)
(* is the ERA_LAW case).  Phase 39 (below) discharges the even       *)
(* prefixes 4 <= B2 <= 36 by a different-shaped era law              *)
(* (EraEven.v); B2 >= 37 (rho >= 35: the residue grind's dip         *)
(* exceeds the frame a2 = 16 in both parities) remains the           *)
(* conditional SETTLED_ITER_GEN above, i.e. an undischarged          *)
(* instance of H_LOOP; such prefixes arise only inside the           *)
(* iterations >= 3 re-formation.                                     *)
Lemma SETTLED_ITER_GEN_odd : forall B2 n,
  Nat.Odd B2 -> B2 <= 35 -> 3 <= B2 -> 2 <= n ->
  exists P' t c,
    run t (entry_sec (entryP B2) (n + 2)) = Some c
    /\ cfg_sim c (entry_sec P' (B2 + 2 * n + 7))
    /\ 1 <= t.
Proof.
  intros B2 n Hodd HB2le HB2 Hn.
  assert (Hsrc : entry_sec (entryP B2) (n + 2)
                 = rcsec (entryP B2) n [(1, 2)]).
  { unfold entry_sec. replace (n + 2 - 2) with n by lia. reflexivity. }
  pose proof (sim_entry (B2 - 1) n) as Hse.
  replace (S (B2 - 1)) with B2 in Hse by lia.
  assert (Hsim : cfg_sim (rcsec (entryP B2) n [(1, 2)])
                         (entry_tgt (B2 - 1) n)).
  { apply cfg_sim_sym. exact Hse. }
  destruct (RECOORD2_uncond B2 n HB2 Hn) as [c1 [Hr1 Hs1]].
  destruct (run_sim_transfer _ _ _ _ Hsim Hr1) as [c1' [Hr1' Hs1']].
  assert (Hsim1 : cfg_sim c1'
    (csec 16 (B2 - 2) 2 ((1, 1) :: repeat (1, 2) (S n)) 1))
    by (eapply cfg_sim_trans; eassumption).
  assert (Hodd2 : Nat.Odd (B2 - 2)).
  { destruct Hodd as [u Hu]. exists (u - 1). lia. }
  destruct (ERA_GEN_proved (B2 - 2) (n + 2) Hodd2 ltac:(lia) ltac:(lia))
    as [P' [cost [c2 [Hr2 Hs2]]]].
  replace (n + 2 - 1) with (S n) in Hr2 by lia.
  destruct (run_trans_sim _ _ _ _ _ _ Hr1' Hsim1 Hr2) as [c2' [Hr HsT]].
  assert (Hs : cfg_sim c2' (rcsec P' (B2 - 2 + 2 * (n + 2) + 3) [(1, 2)]))
    by (eapply cfg_sim_trans; eassumption).
  assert (Hfin : rcsec P' (B2 - 2 + 2 * (n + 2) + 3) [(1, 2)]
                 = entry_sec P' (B2 + 2 * n + 7)).
  { unfold entry_sec.
    replace (B2 - 2 + 2 * (n + 2) + 3) with (B2 + 2 * n + 5) by lia.
    replace (B2 + 2 * n + 7 - 2) with (B2 + 2 * n + 5) by lia.
    reflexivity. }
  rewrite Hfin in Hs.
  rewrite <- Hsrc in Hr.
  exists P'. eexists. exists c2'. split; [exact Hr |].
  split; [exact Hs | lia].
Qed.

Lemma SETTLED_ITER_GEN_odd_step : forall B2 n,
  Nat.Odd B2 -> B2 <= 35 -> 3 <= B2 -> 2 <= n ->
  loop_step (entryP B2) (n + 2).
Proof.
  intros B2 n Hodd HB2le HB2 Hn.
  destruct (SETTLED_ITER_GEN_odd B2 n Hodd HB2le HB2 Hn)
    as [P' [t [c [Hr [Hs Ht]]]]].
  unfold loop_step.
  exists P', (B2 + 2 * n + 7), t, c.
  split; [exact Ht |]. split; [exact Hr |]. split; [exact Hs | lia].
Qed.

(* Phase 39: the same settled iteration at an EVEN two-block        *)
(* prefix, UNCONDITIONAL via EraEven.ERA_GEN_even.  The residue is   *)
(* rho = B2 - 2 = 2k+2 with k = B2/2 - 2; the even era law covers    *)
(* k <= 16, i.e. even B2 with 4 <= B2 <= 36.  The era law's shape    *)
(* differs from ERA_GEN's: the absorption rotates (the residue       *)
(* pair's gap 2 becomes frame), so s1 = 2m + 1 and                   *)
(* beta' = 2 beta + 4 = 2n + 8 -- INDEPENDENT of B2 (the same        *)
(* closed form as the ESC era law), not B2 + 2n + 7.  Together       *)
(* with SETTLED_ITER_GEN_odd, the settled iteration is now           *)
(* unconditional for EVERY B2 with 3 <= B2 <= 36; B2 >= 37 remains   *)
(* on the conditional form (fenced in EraEven.v / the status doc).   *)
Lemma SETTLED_ITER_GEN_even : forall B2 n,
  Nat.Even B2 -> 4 <= B2 -> B2 <= 36 -> 2 <= n ->
  exists P' t c,
    run t (entry_sec (entryP B2) (n + 2)) = Some c
    /\ cfg_sim c (entry_sec P' (2 * n + 8))
    /\ 1 <= t.
Proof.
  intros B2 n Heven HB2lo HB2hi Hn.
  assert (Hsrc : entry_sec (entryP B2) (n + 2)
                 = rcsec (entryP B2) n [(1, 2)]).
  { unfold entry_sec. replace (n + 2 - 2) with n by lia. reflexivity. }
  pose proof (sim_entry (B2 - 1) n) as Hse.
  replace (S (B2 - 1)) with B2 in Hse by lia.
  assert (Hsim : cfg_sim (rcsec (entryP B2) n [(1, 2)])
                         (entry_tgt (B2 - 1) n)).
  { apply cfg_sim_sym. exact Hse. }
  destruct (RECOORD2_uncond B2 n ltac:(lia) Hn) as [c1 [Hr1 Hs1]].
  destruct (run_sim_transfer _ _ _ _ Hsim Hr1) as [c1' [Hr1' Hs1']].
  assert (Hsim1 : cfg_sim c1'
    (csec 16 (B2 - 2) 2 ((1, 1) :: repeat (1, 2) (S n)) 1))
    by (eapply cfg_sim_trans; eassumption).
  destruct Heven as [k' Hk'].
  destruct (ERA_GEN_even (k' - 2) (n + 2) ltac:(lia) ltac:(lia))
    as [P' [cost [c2 [Hr2 Hs2]]]].
  replace (2 * (k' - 2) + 2) with (B2 - 2) in Hr2 by lia.
  replace (n + 2 - 1) with (S n) in Hr2 by lia.
  destruct (run_trans_sim _ _ _ _ _ _ Hr1' Hsim1 Hr2) as [c2' [Hr HsT]].
  assert (Hs : cfg_sim c2' (rcsec P' (2 * (n + 2) + 2) [(1, 2)]))
    by (eapply cfg_sim_trans; eassumption).
  assert (Hfin : rcsec P' (2 * (n + 2) + 2) [(1, 2)]
                 = entry_sec P' (2 * n + 8)).
  { unfold entry_sec.
    replace (2 * (n + 2) + 2) with (2 * n + 6) by lia.
    replace (2 * n + 8 - 2) with (2 * n + 6) by lia.
    reflexivity. }
  rewrite Hfin in Hs.
  rewrite <- Hsrc in Hr.
  exists P'. eexists. exists c2'. split; [exact Hr |].
  split; [exact Hs | lia].
Qed.

Lemma SETTLED_ITER_GEN_even_step : forall B2 n,
  Nat.Even B2 -> 4 <= B2 -> B2 <= 36 -> 2 <= n ->
  loop_step (entryP B2) (n + 2).
Proof.
  intros B2 n Heven HB2lo HB2hi Hn.
  destruct (SETTLED_ITER_GEN_even B2 n Heven HB2lo HB2hi Hn)
    as [P' [t [c [Hr [Hs Ht]]]]].
  unfold loop_step.
  exists P', (2 * n + 8), t, c.
  split; [exact Ht |]. split; [exact Hr |]. split; [exact Hs | lia].
Qed.

(* ----------------------------------------------------------------- *)
(* Part 4: the ESC iteration.                                        *)
(* ----------------------------------------------------------------- *)

(* One ESC iteration at a single-block prefix 0 1^(R+6): PASS to     *)
(* the escape section (= esc_src (R + 6) (beta - 2) by esc_bridge),  *)
(* then ESC_ERA_LAW_31.  beta  |->  beta' = 2 beta + 4.  The next     *)
(* entry prefix is an ESC landing form 0 1^(a+1) ++ enc pb with      *)
(* a >= beta.                                                        *)
Lemma ESC_ITER : forall R beta,
  (R = 2 \/ R = 4 \/ R = 6 \/ R = 8 \/ R = 10 \/ R = 12 \/ R = 14
   \/ (exists m, R = 2 * m + 16 /\ m <= 12)) ->
  4 <= beta ->
  exists P' t c, run t (entry_sec (false :: repeat true (R + 6)) beta) = Some c
    /\ cfg_sim c (entry_sec P' (2 * beta + 4))
    /\ 1 <= t.
Proof.
  intros R beta HR Hb.
  destruct (PASS (false :: repeat true (R + 6)) (beta - 2) ltac:(lia))
    as [c1 [Hr1 Hs1]].
  rewrite (esc_bridge (R + 6) (beta - 2)) in Hs1.
  destruct (ESC_ERA_LAW_31 R beta HR ltac:(lia))
    as [n2 [c2 [pb [a [Hr2 [Hs2 Ha]]]]]].
  destruct (run_trans_sim _ _ _ _ _ _ Hr1 Hs1 Hr2) as [c2' [Hr HsT]].
  assert (Hs : cfg_sim c2' (rcsec (false :: repeat true (S a) ++ enc pb)
                                  (2 * beta + 2) [(1, 2)]))
    by (eapply cfg_sim_trans; eassumption).
  assert (Hfin : rcsec (false :: repeat true (S a) ++ enc pb)
                       (2 * beta + 2) [(1, 2)]
                 = entry_sec (false :: repeat true (S a) ++ enc pb)
                             (2 * beta + 4)).
  { unfold entry_sec.
    replace (2 * beta + 4 - 2) with (2 * beta + 2) by lia.
    reflexivity. }
  rewrite Hfin in Hs.
  exists (false :: repeat true (S a) ++ enc pb).
  eexists. exists c2'. split; [exact Hr |]. split; [exact Hs | lia].
Qed.

Lemma ESC_ITER_step : forall R beta,
  (R = 2 \/ R = 4 \/ R = 6 \/ R = 8 \/ R = 10 \/ R = 12 \/ R = 14
   \/ (exists m, R = 2 * m + 16 /\ m <= 12)) ->
  4 <= beta -> loop_step (false :: repeat true (R + 6)) beta.
Proof.
  intros R beta HR Hb.
  destruct (ESC_ITER R beta HR Hb) as [P' [t [c [Hr [Hs Ht]]]]].
  unfold loop_step.
  exists P', (2 * beta + 4), t, c.
  split; [exact Ht |]. split; [exact Hr |]. split; [exact Hs | lia].
Qed.

(* ----------------------------------------------------------------- *)
(* Part 4b (Phase 33): the ESC iteration past the second re-basing.  *)
(* ----------------------------------------------------------------- *)

(* One ESC iteration at a single-block prefix 0 1^(R+6) for every    *)
(* even R <= 114: PASS + esc_bridge + ESC_ERA_LAW_114 (Grind4.v).    *)
(* beta  |->  beta' = 2 beta + 4.  This discharges H_LOOP's ESC        *)
(* instances for 42 <= R <= 114; R >= 116 remains fenced (Grind4.v). *)
Lemma ESC_ITER_114 : forall R beta,
  (R = 2 \/ R = 4 \/ R = 6 \/ R = 8 \/ R = 10 \/ R = 12 \/ R = 14
   \/ (exists m, R = 2 * m + 16 /\ m <= 12)
   \/ R = 42 \/ R = 44 \/ (exists m, R = 2 * m + 46 /\ m <= 34)) ->
  4 <= beta ->
  exists P' t c, run t (entry_sec (false :: repeat true (R + 6)) beta) = Some c
    /\ cfg_sim c (entry_sec P' (2 * beta + 4))
    /\ 1 <= t.
Proof.
  intros R beta HR Hb.
  destruct (PASS (false :: repeat true (R + 6)) (beta - 2) ltac:(lia))
    as [c1 [Hr1 Hs1]].
  rewrite (esc_bridge (R + 6) (beta - 2)) in Hs1.
  destruct (ESC_ERA_LAW_114 R beta HR ltac:(lia))
    as [n2 [c2 [pb [a [Hr2 [Hs2 Ha]]]]]].
  destruct (run_trans_sim _ _ _ _ _ _ Hr1 Hs1 Hr2) as [c2' [Hr HsT]].
  assert (Hs : cfg_sim c2' (rcsec (false :: repeat true (S a) ++ enc pb)
                                  (2 * beta + 2) [(1, 2)]))
    by (eapply cfg_sim_trans; eassumption).
  assert (Hfin : rcsec (false :: repeat true (S a) ++ enc pb)
                       (2 * beta + 2) [(1, 2)]
                 = entry_sec (false :: repeat true (S a) ++ enc pb)
                             (2 * beta + 4)).
  { unfold entry_sec.
    replace (2 * beta + 4 - 2) with (2 * beta + 2) by lia.
    reflexivity. }
  rewrite Hfin in Hs.
  exists (false :: repeat true (S a) ++ enc pb).
  eexists. exists c2'. split; [exact Hr |]. split; [exact Hs | lia].
Qed.

Lemma ESC_ITER_114_step : forall R beta,
  (R = 2 \/ R = 4 \/ R = 6 \/ R = 8 \/ R = 10 \/ R = 12 \/ R = 14
   \/ (exists m, R = 2 * m + 16 /\ m <= 12)
   \/ R = 42 \/ R = 44 \/ (exists m, R = 2 * m + 46 /\ m <= 34)) ->
  4 <= beta -> loop_step (false :: repeat true (R + 6)) beta.
Proof.
  intros R beta HR Hb.
  destruct (ESC_ITER_114 R beta HR Hb) as [P' [t [c [Hr [Hs Ht]]]]].
  unfold loop_step.
  exists P', (2 * beta + 4), t, c.
  split; [exact Ht |]. split; [exact Hr |]. split; [exact Hs | lia].
Qed.

(* ----------------------------------------------------------------- *)
(* Part 4c (Phase 37): the ESC iteration past the third re-basing.   *)
(* ----------------------------------------------------------------- *)

(* One ESC iteration at a single-block prefix 0 1^(R+6) for every    *)
(* even R <= 268: PASS + esc_bridge + ESC_ERA_LAW_268 (Grind6.v).    *)
(* beta  |->  beta' = 2 beta + 4.  This discharges H_LOOP's ESC        *)
(* instances for 116 <= R <= 268; R >= 270 is discharged by          *)
(* ESC_ITER_602 below (Phase 38, Grind7.v).                            *)
Lemma ESC_ITER_268 : forall R beta,
  ((R = 2 \/ R = 4 \/ R = 6 \/ R = 8 \/ R = 10 \/ R = 12 \/ R = 14
    \/ (exists m, R = 2 * m + 16 /\ m <= 12)
    \/ R = 42 \/ R = 44 \/ (exists m, R = 2 * m + 46 /\ m <= 34))
   \/ (R = 116 \/ R = 118 \/ R = 120
       \/ (exists m, R = 2 * m + 46 /\ 38 <= m <= 111))) ->
  4 <= beta ->
  exists P' t c, run t (entry_sec (false :: repeat true (R + 6)) beta) = Some c
    /\ cfg_sim c (entry_sec P' (2 * beta + 4))
    /\ 1 <= t.
Proof.
  intros R beta HR Hb.
  destruct (PASS (false :: repeat true (R + 6)) (beta - 2) ltac:(lia))
    as [c1 [Hr1 Hs1]].
  rewrite (esc_bridge (R + 6) (beta - 2)) in Hs1.
  destruct (ESC_ERA_LAW_268 R beta HR ltac:(lia))
    as [n2 [c2 [pb [a [Hr2 [Hs2 Ha]]]]]].
  destruct (run_trans_sim _ _ _ _ _ _ Hr1 Hs1 Hr2) as [c2' [Hr HsT]].
  assert (Hs : cfg_sim c2' (rcsec (false :: repeat true (S a) ++ enc pb)
                                  (2 * beta + 2) [(1, 2)]))
    by (eapply cfg_sim_trans; eassumption).
  assert (Hfin : rcsec (false :: repeat true (S a) ++ enc pb)
                       (2 * beta + 2) [(1, 2)]
                 = entry_sec (false :: repeat true (S a) ++ enc pb)
                             (2 * beta + 4)).
  { unfold entry_sec.
    replace (2 * beta + 4 - 2) with (2 * beta + 2) by lia.
    reflexivity. }
  rewrite Hfin in Hs.
  exists (false :: repeat true (S a) ++ enc pb).
  eexists. exists c2'. split; [exact Hr |]. split; [exact Hs | lia].
Qed.

Lemma ESC_ITER_268_step : forall R beta,
  ((R = 2 \/ R = 4 \/ R = 6 \/ R = 8 \/ R = 10 \/ R = 12 \/ R = 14
    \/ (exists m, R = 2 * m + 16 /\ m <= 12)
    \/ R = 42 \/ R = 44 \/ (exists m, R = 2 * m + 46 /\ m <= 34))
   \/ (R = 116 \/ R = 118 \/ R = 120
       \/ (exists m, R = 2 * m + 46 /\ 38 <= m <= 111))) ->
  4 <= beta -> loop_step (false :: repeat true (R + 6)) beta.
Proof.
  intros R beta HR Hb.
  destruct (ESC_ITER_268 R beta HR Hb) as [P' [t [c [Hr [Hs Ht]]]]].
  unfold loop_step.
  exists P', (2 * beta + 4), t, c.
  split; [exact Ht |]. split; [exact Hr |]. split; [exact Hs | lia].
Qed.

(* One ESC iteration at a single-block prefix 0 1^(R+6) for every    *)
(* even R <= 602: PASS + esc_bridge + ESC_ERA_LAW_602 (Grind7.v).    *)
(* beta  |->  beta' = 2 beta + 4.  This discharges H_LOOP's ESC        *)
(* instances for 270 <= R <= 602; R >= 604 is discharged by          *)
(* ESC_ITER_1276 below (Phase 40, Grind8.v).                          *)
Lemma ESC_ITER_602 : forall R beta,
  (((R = 2 \/ R = 4 \/ R = 6 \/ R = 8 \/ R = 10 \/ R = 12 \/ R = 14
    \/ (exists m, R = 2 * m + 16 /\ m <= 12)
    \/ R = 42 \/ R = 44 \/ (exists m, R = 2 * m + 46 /\ m <= 34))
   \/ (R = 116 \/ R = 118 \/ R = 120
       \/ (exists m, R = 2 * m + 46 /\ 38 <= m <= 111)))
   \/ (R = 270 \/ R = 272 \/ R = 274
       \/ (exists m, R = 2 * m + 46 /\ 115 <= m <= 278))) ->
  4 <= beta ->
  exists P' t c, run t (entry_sec (false :: repeat true (R + 6)) beta) = Some c
    /\ cfg_sim c (entry_sec P' (2 * beta + 4))
    /\ 1 <= t.
Proof.
  intros R beta HR Hb.
  destruct (PASS (false :: repeat true (R + 6)) (beta - 2) ltac:(lia))
    as [c1 [Hr1 Hs1]].
  rewrite (esc_bridge (R + 6) (beta - 2)) in Hs1.
  destruct (ESC_ERA_LAW_602 R beta HR ltac:(lia))
    as [n2 [c2 [pb [a [Hr2 [Hs2 Ha]]]]]].
  destruct (run_trans_sim _ _ _ _ _ _ Hr1 Hs1 Hr2) as [c2' [Hr HsT]].
  assert (Hs : cfg_sim c2' (rcsec (false :: repeat true (S a) ++ enc pb)
                                  (2 * beta + 2) [(1, 2)]))
    by (eapply cfg_sim_trans; eassumption).
  assert (Hfin : rcsec (false :: repeat true (S a) ++ enc pb)
                       (2 * beta + 2) [(1, 2)]
                 = entry_sec (false :: repeat true (S a) ++ enc pb)
                             (2 * beta + 4)).
  { unfold entry_sec.
    replace (2 * beta + 4 - 2) with (2 * beta + 2) by lia.
    reflexivity. }
  rewrite Hfin in Hs.
  exists (false :: repeat true (S a) ++ enc pb).
  eexists. exists c2'. split; [exact Hr |]. split; [exact Hs | lia].
Qed.

Lemma ESC_ITER_602_step : forall R beta,
  (((R = 2 \/ R = 4 \/ R = 6 \/ R = 8 \/ R = 10 \/ R = 12 \/ R = 14
    \/ (exists m, R = 2 * m + 16 /\ m <= 12)
    \/ R = 42 \/ R = 44 \/ (exists m, R = 2 * m + 46 /\ m <= 34))
   \/ (R = 116 \/ R = 118 \/ R = 120
       \/ (exists m, R = 2 * m + 46 /\ 38 <= m <= 111)))
   \/ (R = 270 \/ R = 272 \/ R = 274
       \/ (exists m, R = 2 * m + 46 /\ 115 <= m <= 278))) ->
  4 <= beta -> loop_step (false :: repeat true (R + 6)) beta.
Proof.
  intros R beta HR Hb.
  destruct (ESC_ITER_602 R beta HR Hb) as [P' [t [c [Hr [Hs Ht]]]]].
  unfold loop_step.
  exists P', (2 * beta + 4), t, c.
  split; [exact Ht |]. split; [exact Hr |]. split; [exact Hs | lia].
Qed.

(* ----------------------------------------------------------------- *)
(* Part 4d (Phase 40): the ESC iteration past the phase-7 unwind.    *)
(* ----------------------------------------------------------------- *)

(* One ESC iteration at a single-block prefix 0 1^(R+6) for every    *)
(* even R <= 1276: PASS + esc_bridge + ESC_ERA_LAW_1276 (Grind8.v).  *)
(* beta  |->  beta' = 2 beta + 4.  This discharges H_LOOP's ESC        *)
(* instances for 604 <= R <= 1276; R >= 1278 remains fenced          *)
(* (Grind8.v: the phase-7 finish's rounds and final grind at the     *)
(* frame [235; 42; 19] bind at m = 616 -- a phase-8 deviation).      *)
Lemma ESC_ITER_1276 : forall R beta,
  ((((R = 2 \/ R = 4 \/ R = 6 \/ R = 8 \/ R = 10 \/ R = 12 \/ R = 14
    \/ (exists m, R = 2 * m + 16 /\ m <= 12)
    \/ R = 42 \/ R = 44 \/ (exists m, R = 2 * m + 46 /\ m <= 34))
   \/ (R = 116 \/ R = 118 \/ R = 120
       \/ (exists m, R = 2 * m + 46 /\ 38 <= m <= 111)))
   \/ (R = 270 \/ R = 272 \/ R = 274
       \/ (exists m, R = 2 * m + 46 /\ 115 <= m <= 278)))
   \/ (R = 604 \/ R = 606 \/ R = 608
       \/ (exists m, R = 2 * m + 46 /\ 282 <= m <= 615))) ->
  4 <= beta ->
  exists P' t c, run t (entry_sec (false :: repeat true (R + 6)) beta) = Some c
    /\ cfg_sim c (entry_sec P' (2 * beta + 4))
    /\ 1 <= t.
Proof.
  intros R beta HR Hb.
  destruct (PASS (false :: repeat true (R + 6)) (beta - 2) ltac:(lia))
    as [c1 [Hr1 Hs1]].
  rewrite (esc_bridge (R + 6) (beta - 2)) in Hs1.
  destruct (ESC_ERA_LAW_1276 R beta HR ltac:(lia))
    as [n2 [c2 [pb [a [Hr2 [Hs2 Ha]]]]]].
  destruct (run_trans_sim _ _ _ _ _ _ Hr1 Hs1 Hr2) as [c2' [Hr HsT]].
  assert (Hs : cfg_sim c2' (rcsec (false :: repeat true (S a) ++ enc pb)
                                  (2 * beta + 2) [(1, 2)]))
    by (eapply cfg_sim_trans; eassumption).
  assert (Hfin : rcsec (false :: repeat true (S a) ++ enc pb)
                       (2 * beta + 2) [(1, 2)]
                 = entry_sec (false :: repeat true (S a) ++ enc pb)
                             (2 * beta + 4)).
  { unfold entry_sec.
    replace (2 * beta + 4 - 2) with (2 * beta + 2) by lia.
    reflexivity. }
  rewrite Hfin in Hs.
  exists (false :: repeat true (S a) ++ enc pb).
  eexists. exists c2'. split; [exact Hr |]. split; [exact Hs | lia].
Qed.

Lemma ESC_ITER_1276_step : forall R beta,
  ((((R = 2 \/ R = 4 \/ R = 6 \/ R = 8 \/ R = 10 \/ R = 12 \/ R = 14
    \/ (exists m, R = 2 * m + 16 /\ m <= 12)
    \/ R = 42 \/ R = 44 \/ (exists m, R = 2 * m + 46 /\ m <= 34))
   \/ (R = 116 \/ R = 118 \/ R = 120
       \/ (exists m, R = 2 * m + 46 /\ 38 <= m <= 111)))
   \/ (R = 270 \/ R = 272 \/ R = 274
       \/ (exists m, R = 2 * m + 46 /\ 115 <= m <= 278)))
   \/ (R = 604 \/ R = 606 \/ R = 608
       \/ (exists m, R = 2 * m + 46 /\ 282 <= m <= 615))) ->
  4 <= beta -> loop_step (false :: repeat true (R + 6)) beta.
Proof.
  intros R beta HR Hb.
  destruct (ESC_ITER_1276 R beta HR Hb) as [P' [t [c [Hr [Hs Ht]]]]].
  unfold loop_step.
  exists P', (2 * beta + 4), t, c.
  split; [exact Ht |]. split; [exact Hr |]. split; [exact Hs | lia].
Qed.

(* ----------------------------------------------------------------- *)
(* Part 4c (Phase 42): the ESC iteration at every even R >= 1278,    *)
(* modulo Grind10.CASCADE_LANDING.                                   *)
(* ----------------------------------------------------------------- *)

(* One ESC iteration at a single-block prefix 0 1^(R+6) for every    *)
(* even R >= 1278 (R = 2M + 46, M >= 616): PASS + esc_bridge +       *)
(* ESC_ERA_LAW_42 (Grind10.v), which is PHASE7_TO_MID +              *)
(* PHASE8_TO_STAGE_D + CASCADE_LANDING + ESC_ERA_LAW_of.  Phase 42   *)
(* re-read Phase 41's cascade fence: the cascade's terminal config   *)
(* IS the era-landing shape HB pb a 1 (2 beta + 1) [] 1 (the          *)
(* ERA_TAIL source, closed at machine level by REGEN_gen for         *)
(* arbitrary pb), so the phase-8 era law reduces to the single       *)
(* statement CASCADE_LANDING about the cascade over the era-         *)
(* shaped stack family -- stress-tested in rocq/hsim42.py            *)
(* (~50 shrunk-family landings, the odd-residue parity fence,        *)
(* machine REGEN at the terminal; no counterexample on the            *)
(* family).  beta  |->  beta' = 2 beta + 4.  This discharges          *)
(* H_LOOP's ESC instances for every even R >= 1278 modulo            *)
(* CASCADE_LANDING; with ESC_ITER_1276, EVERY even R is covered      *)
(* (unconditionally for R <= 1276, modulo CASCADE_LANDING above).    *)
Lemma ESC_ITER_BIG8 : CASCADE_LANDING ->
  forall M beta, 616 <= M -> 4 <= beta ->
  exists P' t c, run t (entry_sec (false :: repeat true (2 * M + 52)) beta) = Some c
    /\ cfg_sim c (entry_sec P' (2 * beta + 4))
    /\ 1 <= t.
Proof.
  intros HCasc M beta HM Hb.
  destruct (PASS (false :: repeat true (2 * M + 52)) (beta - 2) ltac:(lia))
    as [c1 [Hr1 Hs1]].
  rewrite (esc_bridge (2 * M + 52) (beta - 2)) in Hs1.
  destruct (ESC_ERA_LAW_42 HCasc M beta HM ltac:(lia))
    as [n2 [c2 [pb [a [Hr2 [Hs2 Ha]]]]]].
  destruct (run_trans_sim _ _ _ _ _ _ Hr1 Hs1 Hr2) as [c2' [Hr HsT]].
  assert (Hs : cfg_sim c2' (rcsec (false :: repeat true (S a) ++ enc pb)
                                  (2 * beta + 2) [(1, 2)]))
    by (eapply cfg_sim_trans; eassumption).
  assert (Hfin : rcsec (false :: repeat true (S a) ++ enc pb)
                       (2 * beta + 2) [(1, 2)]
                 = entry_sec (false :: repeat true (S a) ++ enc pb)
                             (2 * beta + 4)).
  { unfold entry_sec.
    replace (2 * beta + 4 - 2) with (2 * beta + 2) by lia.
    reflexivity. }
  rewrite Hfin in Hs.
  exists (false :: repeat true (S a) ++ enc pb).
  eexists. exists c2'. split; [exact Hr |]. split; [exact Hs | lia].
Qed.

Lemma ESC_ITER_BIG8_step : CASCADE_LANDING ->
  forall M beta, 616 <= M -> 4 <= beta ->
  loop_step (false :: repeat true (2 * M + 52)) beta.
Proof.
  intros HCasc M beta HM Hb.
  destruct (ESC_ITER_BIG8 HCasc M beta HM Hb) as [P' [t [c [Hr [Hs Ht]]]]].
  unfold loop_step.
  exists P', (2 * beta + 4), t, c.
  split; [exact Ht |]. split; [exact Hr |]. split; [exact Hs | lia].
Qed.

(* ----------------------------------------------------------------- *)
(* Part 4d (Phase 43): the same discharge modulo the strictly        *)
(* smaller core CASCADE_STAGE4_BIG (Grind11.v).  Phase 43 proved     *)
(* CASCADE_LANDING's stages 1-3 in the era regime (CASCADE_STAGE1,   *)
(* the merged CASCADE_STAGE23 with its r2 = 2 / r2 = 4 dispatch      *)
(* branches, and the M = 618 stage-4 degeneration), so via           *)
(* CASCADE_LANDING_of + ESC_ERA_LAW_43 the ESC instances at every    *)
(* even R >= 1278 now rest on CASCADE_STAGE4_BIG alone: the          *)
(* stage-4 boundary grind of the single pair (2 * M - 1234, 2) at    *)
(* the fixed era frame [428; 57; 5], counter 822, for M >= 1441.     *)
(* H_LOOP's ESC side is NOT closed -- but its residual is one pair   *)
(* at one frame, in place of the whole three-stage cascade.          *)
(* ----------------------------------------------------------------- *)

Lemma ESC_ITER_BIG8_43 : CASCADE_STAGE4_BIG ->
  forall M beta, 616 <= M -> 4 <= beta ->
  exists P' t c, run t (entry_sec (false :: repeat true (2 * M + 52)) beta) = Some c
    /\ cfg_sim c (entry_sec P' (2 * beta + 4))
    /\ 1 <= t.
Proof.
  intros Hbig M beta HM Hb.
  destruct (PASS (false :: repeat true (2 * M + 52)) (beta - 2) ltac:(lia))
    as [c1 [Hr1 Hs1]].
  rewrite (esc_bridge (2 * M + 52) (beta - 2)) in Hs1.
  destruct (ESC_ERA_LAW_43 Hbig M beta HM ltac:(lia))
    as [n2 [c2 [pb [a [Hr2 [Hs2 Ha]]]]]].
  destruct (run_trans_sim _ _ _ _ _ _ Hr1 Hs1 Hr2) as [c2' [Hr HsT]].
  assert (Hs : cfg_sim c2' (rcsec (false :: repeat true (S a) ++ enc pb)
                                  (2 * beta + 2) [(1, 2)]))
    by (eapply cfg_sim_trans; eassumption).
  assert (Hfin : rcsec (false :: repeat true (S a) ++ enc pb)
                       (2 * beta + 2) [(1, 2)]
                 = entry_sec (false :: repeat true (S a) ++ enc pb)
                             (2 * beta + 4)).
  { unfold entry_sec.
    replace (2 * beta + 4 - 2) with (2 * beta + 2) by lia.
    reflexivity. }
  rewrite Hfin in Hs.
  exists (false :: repeat true (S a) ++ enc pb).
  eexists. exists c2'. split; [exact Hr |]. split; [exact Hs | lia].
Qed.

Lemma ESC_ITER_BIG8_43_step : CASCADE_STAGE4_BIG ->
  forall M beta, 616 <= M -> 4 <= beta ->
  loop_step (false :: repeat true (2 * M + 52)) beta.
Proof.
  intros Hbig M beta HM Hb.
  destruct (ESC_ITER_BIG8_43 Hbig M beta HM Hb) as [P' [t [c [Hr [Hs Ht]]]]].
  unfold loop_step.
  exists P', (2 * beta + 4), t, c.
  split; [exact Ht |]. split; [exact Hr |]. split; [exact Hs | lia].
Qed.

(* ----------------------------------------------------------------- *)
(* Part 4e (Phase 44): the same discharge modulo the strictly        *)
(* smaller core CASCADE_STAGE4_TAIL (Grind12.v).  Phase 44           *)
(* characterised the stage-4 boundary grind at the general           *)
(* 3-block frame [f; p; 5] (rocq/hsim44.py, ALL PASS) and            *)
(* mechanised every segment: GG_boundary (the dip-aware rounds:      *)
(* a - 1 clean rounds, then the budget-exhaustion round through      *)
(* DIPDESC), SEG1 (boundary grind + PX2A re-basing), SEG2 (PUSH +    *)
(* boundary grind + PX2B5), T1, T2 (TRANS2_1 onto [p + 5; 0]),       *)
(* T3 (the era regime's second boundary grind + PX2A0) and T4        *)
(* (the PX2B0 dip onto the bottom frame []).  Via                     *)
(* CASCADE_STAGE4_BIG_of + ESC_ERA_LAW_44 the ESC instances at       *)
(* every even R >= 1278 now rest on CASCADE_STAGE4_TAIL alone:       *)
(* the tail traversal HB [] 0 1 5 (TAILs q v3 vM a b) -> the era     *)
(* landing, at the bottom frame, with the era parities baked in.     *)
(* H_LOOP's ESC side is NOT closed -- but its residual is the        *)
(* tail at the empty frame, in place of one pair at [428; 57; 5].    *)
(* ----------------------------------------------------------------- *)

Lemma ESC_ITER_BIG8_44 : CASCADE_STAGE4_TAIL ->
  forall M beta, 616 <= M -> 4 <= beta ->
  exists P' t c, run t (entry_sec (false :: repeat true (2 * M + 52)) beta) = Some c
    /\ cfg_sim c (entry_sec P' (2 * beta + 4))
    /\ 1 <= t.
Proof.
  intros Htail M beta HM Hb.
  destruct (PASS (false :: repeat true (2 * M + 52)) (beta - 2) ltac:(lia))
    as [c1 [Hr1 Hs1]].
  rewrite (esc_bridge (2 * M + 52) (beta - 2)) in Hs1.
  destruct (ESC_ERA_LAW_44 Htail M beta HM ltac:(lia))
    as [n2 [c2 [pb [a [Hr2 [Hs2 Ha]]]]]].
  destruct (run_trans_sim _ _ _ _ _ _ Hr1 Hs1 Hr2) as [c2' [Hr HsT]].
  assert (Hs : cfg_sim c2' (rcsec (false :: repeat true (S a) ++ enc pb)
                                  (2 * beta + 2) [(1, 2)]))
    by (eapply cfg_sim_trans; eassumption).
  assert (Hfin : rcsec (false :: repeat true (S a) ++ enc pb)
                       (2 * beta + 2) [(1, 2)]
                 = entry_sec (false :: repeat true (S a) ++ enc pb)
                             (2 * beta + 4)).
  { unfold entry_sec.
    replace (2 * beta + 4 - 2) with (2 * beta + 2) by lia.
    reflexivity. }
  rewrite Hfin in Hs.
  exists (false :: repeat true (S a) ++ enc pb).
  eexists. exists c2'. split; [exact Hr |]. split; [exact Hs | lia].
Qed.

Lemma ESC_ITER_BIG8_44_step : CASCADE_STAGE4_TAIL ->
  forall M beta, 616 <= M -> 4 <= beta ->
  loop_step (false :: repeat true (2 * M + 52)) beta.
Proof.
  intros Htail M beta HM Hb.
  destruct (ESC_ITER_BIG8_44 Htail M beta HM Hb) as [P' [t [c [Hr [Hs Ht]]]]].
  unfold loop_step.
  exists P', (2 * beta + 4), t, c.
  split; [exact Ht |]. split; [exact Hr |]. split; [exact Hs | lia].
Qed.

(* ----------------------------------------------------------------- *)
(* Part 4f (Phase 45): the same discharge modulo the strictly        *)
(* smaller core TAIL2_BIG (Grind13.v).  Phase 45 characterised       *)
(* Grind12's CASCADE_STAGE4_TAIL at the era slice (28, 34, 822)      *)
(* -- the only instantiation CASCADE_STAGE4_BIG_of ever uses         *)
(* (rocq/hsim45.py, ALL PASS) -- and mechanised its three layers:    *)
(* layer 0 (TAIL_LAYER0: GG_boundary twice, PX2Bgen, hGRIND_even),   *)
(* layer 1 (TAIL_LAYER1: hGRIND_even 119, GG_clean 31) and the       *)
(* layer-2 residue in the clean range vM <= 1652 (TAIL2_CLEAN:       *)
(* GG_clean floor vM - 2 <= 1650).  The residual TAIL2_BIG is the    *)
(* layer-2 residue totality at the ONE fixed state                   *)
(* HB [243; 135; 35; 20; 0] 893 1 1651 ((2 * vM + 2, 2) :: (1, 1)    *)
(* :: (1, 2)^(beta - 1)) for vM >= 1653, where the pair enters       *)
(* the boundary regime (GG_boundary (1650, vM - 3), then a PX2A      *)
(* dip descent whose sub-parses are frame-dependent; the macro      *)
(* walk completes there but with vM-growing length -- no uniform     *)
(* cycle in the current vocabulary).  Via CASCADE_STAGE4_BIG_45 +    *)
(* ESC_ERA_LAW_45 the ESC instances at every even R >= 1278 now      *)
(* rest on TAIL2_BIG alone.  Grind12's universal                     *)
(* CASCADE_STAGE4_TAIL remains unproved -- it is strictly            *)
(* stronger than the proof needs.                                    *)
(* ----------------------------------------------------------------- *)

Lemma ESC_ITER_BIG8_45 : TAIL2_BIG ->
  forall M beta, 616 <= M -> 4 <= beta ->
  exists P' t c, run t (entry_sec (false :: repeat true (2 * M + 52)) beta) = Some c
    /\ cfg_sim c (entry_sec P' (2 * beta + 4))
    /\ 1 <= t.
Proof.
  intros Hbig M beta HM Hb.
  destruct (PASS (false :: repeat true (2 * M + 52)) (beta - 2) ltac:(lia))
    as [c1 [Hr1 Hs1]].
  rewrite (esc_bridge (2 * M + 52) (beta - 2)) in Hs1.
  destruct (ESC_ERA_LAW_45 Hbig M beta HM ltac:(lia))
    as [n2 [c2 [pb [a [Hr2 [Hs2 Ha]]]]]].
  destruct (run_trans_sim _ _ _ _ _ _ Hr1 Hs1 Hr2) as [c2' [Hr HsT]].
  assert (Hs : cfg_sim c2' (rcsec (false :: repeat true (S a) ++ enc pb)
                                  (2 * beta + 2) [(1, 2)]))
    by (eapply cfg_sim_trans; eassumption).
  assert (Hfin : rcsec (false :: repeat true (S a) ++ enc pb)
                       (2 * beta + 2) [(1, 2)]
                 = entry_sec (false :: repeat true (S a) ++ enc pb)
                             (2 * beta + 4)).
  { unfold entry_sec.
    replace (2 * beta + 4 - 2) with (2 * beta + 2) by lia.
    reflexivity. }
  rewrite Hfin in Hs.
  exists (false :: repeat true (S a) ++ enc pb).
  eexists. exists c2'. split; [exact Hr |]. split; [exact Hs | lia].
Qed.

Lemma ESC_ITER_BIG8_45_step : TAIL2_BIG ->
  forall M beta, 616 <= M -> 4 <= beta ->
  loop_step (false :: repeat true (2 * M + 52)) beta.
Proof.
  intros Hbig M beta HM Hb.
  destruct (ESC_ITER_BIG8_45 Hbig M beta HM Hb) as [P' [t [c [Hr [Hs Ht]]]]].
  unfold loop_step.
  exists P', (2 * beta + 4), t, c.
  split; [exact Ht |]. split; [exact Hr |]. split; [exact Hs | lia].
Qed.

(* ----------------------------------------------------------------- *)
(* Part 4g (Phase 46): the same discharge modulo the strictly       *)
(* smaller core TAIL2_END (Grind14.v).  Phase 46 characterised      *)
(* the TAIL2_BIG descent (rocq/hsim46.py, ALL PASS): from the       *)
(* PX2A landing at frame [135; 35; 20; 0] the descent is a fixed    *)
(* parse, uniform in (k, beta) with k = vM - 1652 -- four dip       *)
(* levels closed by the new DIPGRIND, frame regrowth, and two       *)
(* clean grinds (CLEANG_odd) -- landing on the END state            *)
(* HB [317; 40; 14; 5] 2204 1 3711 ((2k, 2) :: (1, 1) ::            *)
(* (1, 2)^(beta - 1)) (DESCENT46, no side conditions).  The END     *)
(* state closes for 1 <= k <= 3713 (END46_1/2/3/big; the last       *)
(* segment is CLEANG_even at counter 3710, whose floor              *)
(* 2k - 6 <= 2 * 3710 is exactly k <= 3713).  Hence TAIL2_BIG is    *)
(* proved for 1653 <= vM <= 5365, and for vM >= 5366 it rests on    *)
(* TAIL2_END alone: the totality of the ONE pair (2k, 2) at the     *)
(* ONE fixed END state, k >= 3714.  At k >= 3714 the END rounds     *)
(* take the DIPDESC boundary and the walk descends again with       *)
(* k-dependent finals -- no finite case analysis in the current     *)
(* vocabulary closes every k.  Via TAIL2_BIG_of + ESC_ERA_LAW_46    *)
(* the ESC instances at every even R >= 1278 now rest on            *)
(* TAIL2_END alone.                                                 *)
(* ----------------------------------------------------------------- *)

Lemma ESC_ITER_BIG8_46 : TAIL2_END ->
  forall M beta, 616 <= M -> 4 <= beta ->
  exists P' t c, run t (entry_sec (false :: repeat true (2 * M + 52)) beta) = Some c
    /\ cfg_sim c (entry_sec P' (2 * beta + 4))
    /\ 1 <= t.
Proof.
  intros Hend M beta HM Hb.
  destruct (PASS (false :: repeat true (2 * M + 52)) (beta - 2) ltac:(lia))
    as [c1 [Hr1 Hs1]].
  rewrite (esc_bridge (2 * M + 52) (beta - 2)) in Hs1.
  destruct (ESC_ERA_LAW_46 Hend M beta HM ltac:(lia))
    as [n2 [c2 [pb [a [Hr2 [Hs2 Ha]]]]]].
  destruct (run_trans_sim _ _ _ _ _ _ Hr1 Hs1 Hr2) as [c2' [Hr HsT]].
  assert (Hs : cfg_sim c2' (rcsec (false :: repeat true (S a) ++ enc pb)
                                  (2 * beta + 2) [(1, 2)]))
    by (eapply cfg_sim_trans; eassumption).
  assert (Hfin : rcsec (false :: repeat true (S a) ++ enc pb)
                       (2 * beta + 2) [(1, 2)]
                 = entry_sec (false :: repeat true (S a) ++ enc pb)
                             (2 * beta + 4)).
  { unfold entry_sec.
    replace (2 * beta + 4 - 2) with (2 * beta + 2) by lia.
    reflexivity. }
  rewrite Hfin in Hs.
  exists (false :: repeat true (S a) ++ enc pb).
  eexists. exists c2'. split; [exact Hr |]. split; [exact Hs | lia].
Qed.

Lemma ESC_ITER_BIG8_46_step : TAIL2_END ->
  forall M beta, 616 <= M -> 4 <= beta ->
  loop_step (false :: repeat true (2 * M + 52)) beta.
Proof.
  intros Hend M beta HM Hb.
  destruct (ESC_ITER_BIG8_46 Hend M beta HM Hb) as [P' [t [c [Hr [Hs Ht]]]]].
  unfold loop_step.
  exists P', (2 * beta + 4), t, c.
  split; [exact Ht |]. split; [exact Hr |]. split; [exact Hs | lia].
Qed.

(* ----------------------------------------------------------------- *)
(* Part 4h (Phase 47): the same discharge modulo the strictly       *)
(* smaller core TAIL2_END2 (Grind15.v).  Phase 47 characterised     *)
(* the first re-descent cycle of the END state (rocq/hsim47.py,     *)
(* ALL PASS): it is a FIXED parse, uniform in (k, beta) -- front,   *)
(* DIPGRIND (3710, rho) with rho = 2(k - 3713), the 34-segment      *)
(* CASCADE47 at an arbitrary carried tail, pop12 3712 -- landing    *)
(* on the TOP state HB [1279; 745; 151; 77; 35; 20; 0] 4001 1       *)
(* 7427 ((rho, 2) :: (1, 1) :: (1, 2)^(beta - 1)).  TOP closes      *)
(* for rho = 2, 4, 6 outright and for 8 <= rho <= 14858 by          *)
(* CLEANG_even at counter 7426 (floor exactly rho <= 14858), so     *)
(* TAIL2_END is proved for 3714 <= k <= 11142.  For rho >= 14860    *)
(* the GRIND2 pair takes the DIPDESC boundary a second time and     *)
(* the walk descends through a NEW cascade (different constants,    *)
(* not a periodic cycle); the residual is TAIL2_END2: the TOP       *)
(* totality at rho = 2j, j >= 7430.  Via TAIL2_END_of47 +           *)
(* ESC_ERA_LAW_47 the ESC instances at every even R >= 1278 now     *)
(* rest on TAIL2_END2 alone.                                        *)
(* ----------------------------------------------------------------- *)

Lemma ESC_ITER_BIG8_47 : TAIL2_END2 ->
  forall M beta, 616 <= M -> 4 <= beta ->
  exists P' t c, run t (entry_sec (false :: repeat true (2 * M + 52)) beta) = Some c
    /\ cfg_sim c (entry_sec P' (2 * beta + 4))
    /\ 1 <= t.
Proof.
  intros Hend M beta HM Hb.
  destruct (PASS (false :: repeat true (2 * M + 52)) (beta - 2) ltac:(lia))
    as [c1 [Hr1 Hs1]].
  rewrite (esc_bridge (2 * M + 52) (beta - 2)) in Hs1.
  destruct (ESC_ERA_LAW_47 Hend M beta HM ltac:(lia))
    as [n2 [c2 [pb [a [Hr2 [Hs2 Ha]]]]]].
  destruct (run_trans_sim _ _ _ _ _ _ Hr1 Hs1 Hr2) as [c2' [Hr HsT]].
  assert (Hs : cfg_sim c2' (rcsec (false :: repeat true (S a) ++ enc pb)
                                  (2 * beta + 2) [(1, 2)]))
    by (eapply cfg_sim_trans; eassumption).
  assert (Hfin : rcsec (false :: repeat true (S a) ++ enc pb)
                       (2 * beta + 2) [(1, 2)]
                 = entry_sec (false :: repeat true (S a) ++ enc pb)
                             (2 * beta + 4)).
  { unfold entry_sec.
    replace (2 * beta + 4 - 2) with (2 * beta + 2) by lia.
    reflexivity. }
  rewrite Hfin in Hs.
  exists (false :: repeat true (S a) ++ enc pb).
  eexists. exists c2'. split; [exact Hr |]. split; [exact Hs | lia].
Qed.
Lemma ESC_ITER_BIG8_47_step : TAIL2_END2 ->
  forall M beta, 616 <= M -> 4 <= beta ->
  loop_step (false :: repeat true (2 * M + 52)) beta.
Proof.
  intros Hend M beta HM Hb.
  destruct (ESC_ITER_BIG8_47 Hend M beta HM Hb) as [P' [t [c [Hr [Hs Ht]]]]].
  unfold loop_step.
  exists P', (2 * beta + 4), t, c.
  split; [exact Ht |]. split; [exact Hr |]. split; [exact Hs | lia].
Qed.

(* ----------------------------------------------------------------- *)
(* Part 4i (Phase 48): the same discharge modulo the strictly       *)
(* smaller core TAIL2_END3 (Grind16.v).  Phase 48 characterised     *)
(* the second re-descent of the TOP state (rocq/hsim48.py, ALL      *)
(* PASS): TOP's front + GRIND2 + DIPGRIND (7426, 2(j - 7429))       *)
(* lands on the DIP2 spine, from which a FIXED 26-waypoint parse    *)
(* CASCADE48 (arbitrary tail; dip levels DIPGRIND (1277, 1441),     *)
(* (149, 441), (33, 5), (3, 6), (3, 2)) regrows the stack onto      *)
(* the TOP2 state HB [1589; 225; 40; 14; 5] 10430 1 16299           *)
(* ((r, 2) :: (1, 1) :: (1, 2)^(beta - 1)), r = 2(j - 7429).  TOP2   *)
(* closes for r = 2, 4, 6 outright and for 8 <= r <= 32602 by       *)
(* CLEANG_even at counter 16298 (floor exactly r <= 32602; the      *)
(* counter is the shuttle 16298 moved into the counter slot by      *)
(* TUP2_1 -- an earlier draft's 10430 was refuted by the harness),  *)
(* so TAIL2_END2 is proved for 7430 <= j <= 23730.  For r >= 32604  *)
(* the GRIND3 pair takes the DIPDESC boundary a third time and      *)
(* the walk descends through a THIRD cascade (new constants         *)
(* again, not a periodic cycle); the residual is TAIL2_END3: the    *)
(* TOP2 totality at r = 2j, j >= 16302.  Via TAIL2_END2_of48 +      *)
(* ESC_ERA_LAW_48 the ESC instances at every even R >= 1278 now     *)
(* rest on TAIL2_END3 alone.                                        *)
(* ----------------------------------------------------------------- *)

Lemma ESC_ITER_BIG8_48 : TAIL2_END3 ->
  forall M beta, 616 <= M -> 4 <= beta ->
  exists P' t c, run t (entry_sec (false :: repeat true (2 * M + 52)) beta) = Some c
    /\ cfg_sim c (entry_sec P' (2 * beta + 4))
    /\ 1 <= t.
Proof.
  intros Hend M beta HM Hb.
  destruct (PASS (false :: repeat true (2 * M + 52)) (beta - 2) ltac:(lia))
    as [c1 [Hr1 Hs1]].
  rewrite (esc_bridge (2 * M + 52) (beta - 2)) in Hs1.
  destruct (ESC_ERA_LAW_48 Hend M beta HM ltac:(lia))
    as [n2 [c2 [pb [a [Hr2 [Hs2 Ha]]]]]].
  destruct (run_trans_sim _ _ _ _ _ _ Hr1 Hs1 Hr2) as [c2' [Hr HsT]].
  assert (Hs : cfg_sim c2' (rcsec (false :: repeat true (S a) ++ enc pb)
                                  (2 * beta + 2) [(1, 2)]))
    by (eapply cfg_sim_trans; eassumption).
  assert (Hfin : rcsec (false :: repeat true (S a) ++ enc pb)
                       (2 * beta + 2) [(1, 2)]
                 = entry_sec (false :: repeat true (S a) ++ enc pb)
                             (2 * beta + 4)).
  { unfold entry_sec.
    replace (2 * beta + 4 - 2) with (2 * beta + 2) by lia.
    reflexivity. }
  rewrite Hfin in Hs.
  exists (false :: repeat true (S a) ++ enc pb).
  eexists. exists c2'. split; [exact Hr |]. split; [exact Hs | lia].
Qed.
Lemma ESC_ITER_BIG8_48_step : TAIL2_END3 ->
  forall M beta, 616 <= M -> 4 <= beta ->
  loop_step (false :: repeat true (2 * M + 52)) beta.
Proof.
  intros Hend M beta HM Hb.
  destruct (ESC_ITER_BIG8_48 Hend M beta HM Hb) as [P' [t [c [Hr [Hs Ht]]]]].
  unfold loop_step.
  exists P', (2 * beta + 4), t, c.
  split; [exact Ht |]. split; [exact Hr |]. split; [exact Hs | lia].
Qed.

(* ----------------------------------------------------------------- *)
(* Part 4j (Phase 49): the same discharge modulo the strictly       *)
(* smaller core TAIL2_END4 (Grind17.v).  Phase 49 characterised     *)
(* the third re-descent of the TOP2 state (rocq/hsim49.py, ALL      *)
(* PASS): TOP2's front + GRIND3 + DIPGRIND (16298, 2(j - 16301))    *)
(* lands on the DIP3 spine, from which a FIXED 49-waypoint parse    *)
(* CASCADE49 (arbitrary tail; DIPGRIND levels (1587, 7250),         *)
(* (38, 143), (3, 2), (3322, 600), (52, 1563), (112, 1333),         *)
(* (3, 45), (13, 13), (242, 843), (18, 108), (43, 16), (3, 6),      *)
(* (18, 2), (3, 2)) regrows the stack onto the TOP3 state           *)
(* HB [7493; 3816; 259; 93; 50; 14; 5] 16899 1 32603                *)
(* ((r3, 2) :: (1, 1) :: (1, 2)^(beta - 1)), r3 = 2(j - 16301).     *)
(* TOP3 closes for r3 = 2, 4, 6 outright and for                    *)
(* 8 <= r3 <= 65210 by CLEANG_even at counter 32602 (floor          *)
(* exactly r3 <= 65210; the counter is again the shuttle moved      *)
(* into the counter slot by TUP2_1), so TAIL2_END3 is proved        *)
(* for 16302 <= j <= 48906.  For r3 >= 65212 the GRIND4 pair        *)
(* takes the DIPDESC boundary a fourth time and the walk            *)
(* descends through a FOURTH cascade (new constants again, not      *)
(* a periodic cycle); the residual is TAIL2_END4: the TOP3          *)
(* totality at r3 = 2j, j >= 32606.  Via TAIL2_END3_of49 +          *)
(* ESC_ERA_LAW_49 the ESC instances at every even R >= 1278 now     *)
(* rest on TAIL2_END4 alone.                                        *)
(* ----------------------------------------------------------------- *)

Lemma ESC_ITER_BIG8_49 : TAIL2_END4 ->
  forall M beta, 616 <= M -> 4 <= beta ->
  exists P' t c, run t (entry_sec (false :: repeat true (2 * M + 52)) beta) = Some c
    /\ cfg_sim c (entry_sec P' (2 * beta + 4))
    /\ 1 <= t.
Proof.
  intros Hend M beta HM Hb.
  destruct (PASS (false :: repeat true (2 * M + 52)) (beta - 2) ltac:(lia))
    as [c1 [Hr1 Hs1]].
  rewrite (esc_bridge (2 * M + 52) (beta - 2)) in Hs1.
  destruct (ESC_ERA_LAW_49 Hend M beta HM ltac:(lia))
    as [n2 [c2 [pb [a [Hr2 [Hs2 Ha]]]]]].
  destruct (run_trans_sim _ _ _ _ _ _ Hr1 Hs1 Hr2) as [c2' [Hr HsT]].
  assert (Hs : cfg_sim c2' (rcsec (false :: repeat true (S a) ++ enc pb)
                                  (2 * beta + 2) [(1, 2)]))
    by (eapply cfg_sim_trans; eassumption).
  assert (Hfin : rcsec (false :: repeat true (S a) ++ enc pb)
                       (2 * beta + 2) [(1, 2)]
                 = entry_sec (false :: repeat true (S a) ++ enc pb)
                             (2 * beta + 4)).
  { unfold entry_sec.
    replace (2 * beta + 4 - 2) with (2 * beta + 2) by lia.
    reflexivity. }
  rewrite Hfin in Hs.
  exists (false :: repeat true (S a) ++ enc pb).
  eexists. exists c2'. split; [exact Hr |]. split; [exact Hs | lia].
Qed.
Lemma ESC_ITER_BIG8_49_step : TAIL2_END4 ->
  forall M beta, 616 <= M -> 4 <= beta ->
  loop_step (false :: repeat true (2 * M + 52)) beta.
Proof.
  intros Hend M beta HM Hb.
  destruct (ESC_ITER_BIG8_49 Hend M beta HM Hb) as [P' [t [c [Hr [Hs Ht]]]]].
  unfold loop_step.
  exists P', (2 * beta + 4), t, c.
  split; [exact Ht |]. split; [exact Hr |]. split; [exact Hs | lia].
Qed.

(* ----------------------------------------------------------------- *)
(* Part 4k (Phase 50): the same discharge modulo the strictly       *)
(* smaller core TAIL2_END5 (Grind18.v).  Phase 50 characterised     *)
(* the fourth re-descent of the TOP3 state (rocq/hsim50.py, ALL     *)
(* PASS): TOP3's front + GRIND4 + DIPGRIND (32602, 2(j - 32605))    *)
(* lands on the DIP4 spine, from which a FIXED 82-waypoint parse    *)
(* CASCADE50 (arbitrary tail; DIPGRIND levels (7491, 1911),         *)
(* (257, 3296), (612, 2066), (12, 279), (32, 209), (3, 5),          *)
(* (3, 2), (74, 55), (3, 37), (3, 2), (13, 5)) regrows the stack    *)
(* onto the TOP4 state                                              *)
(* HB [9558; 1285; 774; 112; 20; 0] 47594 1 67121                   *)
(* ((r4, 2) :: (1, 1) :: (1, 2)^(beta - 1)), r4 = 2(j - 32605).     *)
(* TOP4 closes for r4 = 2, 4, 6 outright and for                    *)
(* 8 <= r4 <= 134246 by CLEANG_even at counter 67120 (floor         *)
(* exactly r4 <= 134246; the counter is again the shuttle moved     *)
(* into the counter slot by TUP2_1), so TAIL2_END4 is proved        *)
(* for 32606 <= j <= 99728.  For r4 >= 134248 the GRIND5 pair       *)
(* takes the DIPDESC boundary a fifth time and the walk             *)
(* descends through a FIFTH cascade (new constants again, not       *)
(* a periodic cycle); the residual is TAIL2_END5: the TOP4          *)
(* totality at r4 = 2j, j >= 67124.  Via TAIL2_END4_of50 +          *)
(* ESC_ERA_LAW_50 the ESC instances at every even R >= 1278 now     *)
(* rest on TAIL2_END5 alone.                                        *)
(* ----------------------------------------------------------------- *)

Lemma ESC_ITER_BIG8_50 : TAIL2_END5 ->
  forall M beta, 616 <= M -> 4 <= beta ->
  exists P' t c, run t (entry_sec (false :: repeat true (2 * M + 52)) beta) = Some c
    /\ cfg_sim c (entry_sec P' (2 * beta + 4))
    /\ 1 <= t.
Proof.
  intros Hend M beta HM Hb.
  destruct (PASS (false :: repeat true (2 * M + 52)) (beta - 2) ltac:(lia))
    as [c1 [Hr1 Hs1]].
  rewrite (esc_bridge (2 * M + 52) (beta - 2)) in Hs1.
  destruct (ESC_ERA_LAW_50 Hend M beta HM ltac:(lia))
    as [n2 [c2 [pb [a [Hr2 [Hs2 Ha]]]]]].
  destruct (run_trans_sim _ _ _ _ _ _ Hr1 Hs1 Hr2) as [c2' [Hr HsT]].
  assert (Hs : cfg_sim c2' (rcsec (false :: repeat true (S a) ++ enc pb)
                                  (2 * beta + 2) [(1, 2)]))
    by (eapply cfg_sim_trans; eassumption).
  assert (Hfin : rcsec (false :: repeat true (S a) ++ enc pb)
                       (2 * beta + 2) [(1, 2)]
                 = entry_sec (false :: repeat true (S a) ++ enc pb)
                             (2 * beta + 4)).
  { unfold entry_sec.
    replace (2 * beta + 4 - 2) with (2 * beta + 2) by lia.
    reflexivity. }
  rewrite Hfin in Hs.
  exists (false :: repeat true (S a) ++ enc pb).
  eexists. exists c2'. split; [exact Hr |]. split; [exact Hs | lia].
Qed.
Lemma ESC_ITER_BIG8_50_step : TAIL2_END5 ->
  forall M beta, 616 <= M -> 4 <= beta ->
  loop_step (false :: repeat true (2 * M + 52)) beta.
Proof.
  intros Hend M beta HM Hb.
  destruct (ESC_ITER_BIG8_50 Hend M beta HM Hb) as [P' [t [c [Hr [Hs Ht]]]]].
  unfold loop_step.
  exists P', (2 * beta + 4), t, c.
  split; [exact Ht |]. split; [exact Hr |]. split; [exact Hs | lia].
Qed.

(* Part 4l (Phase 51): the same discharge modulo the strictly       *)
(* smaller core TAIL2_END6 (Grind19.v).  Phase 51 characterised     *)
(* the fifth re-descent of the TOP4 state (rocq/hsim51.py, ALL       *)
(* PASS): TOP4's front + GRIND5 + DIPGRIND (67120, 2(j - 67123))     *)
(* lands on the DIP5 spine, from which a FIXED 16-waypoint parse     *)
(* CASCADE51 (arbitrary tail; DIPGRIND level (9556, 28476),          *)
(* CLEANG_even 14234) regrows the stack onto the TOP5 state          *)
(* HB [20403; 10332; 112; 20; 0] 95597 1 134247                      *)
(* ((r5, 2) :: (1, 1) :: (1, 2)^(beta - 1)), r5 = 2(j - 67123).      *)
(* TOP5 closes for r5 = 2, 4, 6 outright and for                     *)
(* 8 <= r5 <= 268498 by CLEANG_even at counter 134246 (floor         *)
(* exactly r5 <= 268498; the counter is again the shuttle moved      *)
(* into the counter slot by TUP2_1), so TAIL2_END5 is proved         *)
(* for 67124 <= j <= 201372.  For r5 >= 268500 the GRIND6 pair       *)
(* takes the DIPDESC boundary a sixth time and the walk              *)
(* descends through a SIXTH cascade (new constants again, not        *)
(* a periodic cycle); the residual is TAIL2_END6: the TOP5           *)
(* totality at r5 = 2j, j >= 134250.  Via TAIL2_END5_of51 +          *)
(* ESC_ERA_LAW_51 the ESC instances at every even R >= 1278 now      *)
(* rest on TAIL2_END6 alone.                                         *)
(* ----------------------------------------------------------------- *)

Lemma ESC_ITER_BIG8_51 : TAIL2_END6 ->
  forall M beta, 616 <= M -> 4 <= beta ->
  exists P' t c, run t (entry_sec (false :: repeat true (2 * M + 52)) beta) = Some c
    /\ cfg_sim c (entry_sec P' (2 * beta + 4))
    /\ 1 <= t.
Proof.
  intros Hend M beta HM Hb.
  destruct (PASS (false :: repeat true (2 * M + 52)) (beta - 2) ltac:(lia))
    as [c1 [Hr1 Hs1]].
  rewrite (esc_bridge (2 * M + 52) (beta - 2)) in Hs1.
  destruct (ESC_ERA_LAW_51 Hend M beta HM ltac:(lia))
    as [n2 [c2 [pb [a [Hr2 [Hs2 Ha]]]]]].
  destruct (run_trans_sim _ _ _ _ _ _ Hr1 Hs1 Hr2) as [c2' [Hr HsT]].
  assert (Hs : cfg_sim c2' (rcsec (false :: repeat true (S a) ++ enc pb)
                                  (2 * beta + 2) [(1, 2)]))
    by (eapply cfg_sim_trans; eassumption).
  assert (Hfin : rcsec (false :: repeat true (S a) ++ enc pb)
                       (2 * beta + 2) [(1, 2)]
                 = entry_sec (false :: repeat true (S a) ++ enc pb)
                             (2 * beta + 4)).
  { unfold entry_sec.
    replace (2 * beta + 4 - 2) with (2 * beta + 2) by lia.
    reflexivity. }
  rewrite Hfin in Hs.
  exists (false :: repeat true (S a) ++ enc pb).
  eexists. exists c2'. split; [exact Hr |]. split; [exact Hs | lia].
Qed.
Lemma ESC_ITER_BIG8_51_step : TAIL2_END6 ->
  forall M beta, 616 <= M -> 4 <= beta ->
  loop_step (false :: repeat true (2 * M + 52)) beta.
Proof.
  intros Hend M beta HM Hb.
  destruct (ESC_ITER_BIG8_51 Hend M beta HM Hb) as [P' [t [c [Hr [Hs Ht]]]]].
  unfold loop_step.
  exists P', (2 * beta + 4), t, c.
  split; [exact Ht |]. split; [exact Hr |]. split; [exact Hs | lia].
Qed.

(* Part 4m (Phase 52): the same discharge modulo the strictly       *)
(* smaller core TAIL2_END7 (Grind20.v).  Phase 52 characterised     *)
(* the sixth re-descent of the TOP5 state (rocq/hsim52.py, ALL       *)
(* PASS): TOP5's front + GRIND6 + DIPGRIND (134246, 2(j - 134249))   *)
(* lands on the DIP6 spine, from which a FIXED 227-step parse       *)
(* CASCADE52 (arbitrary tail; 22 DIPGRIND levels, the last being    *)
(* the (20401, 54789) residue consumed by CLEANG_odd 27390)          *)
(* regrows the stack onto the TOP6 state                             *)
(* HB [23252; 3931; 2847; 569; 287; 14; 5] 175058 1 323287           *)
(* ((r6, 2) :: (1, 1) :: (1, 2)^(beta - 1)), r6 = 2(j - 134249).     *)
(* TOP6 closes for r6 = 2, 4, 6 outright and for                     *)
(* 8 <= r6 <= 646578 by CLEANG_even at counter 323286 (floor         *)
(* exactly r6 <= 646578; the counter is again the shuttle moved      *)
(* into the counter slot by TUP2_1), so TAIL2_END6 is proved         *)
(* for 134250 <= j <= 457538.  For r6 >= 646580 the GRIND7 pair      *)
(* takes the DIPDESC boundary a seventh time and the walk            *)
(* descends through a SEVENTH cascade (new constants again, not      *)
(* a periodic cycle); the residual is TAIL2_END7: the TOP6           *)
(* totality at r6 = 2j, j >= 323290.  Via TAIL2_END6_of52 +          *)
(* ESC_ERA_LAW_52 the ESC instances at every even R >= 1278 now      *)
(* rest on TAIL2_END7 alone.                                         *)
(* ----------------------------------------------------------------- *)

Lemma ESC_ITER_BIG8_52 : TAIL2_END7 ->
  forall M beta, 616 <= M -> 4 <= beta ->
  exists P' t c, run t (entry_sec (false :: repeat true (2 * M + 52)) beta) = Some c
    /\ cfg_sim c (entry_sec P' (2 * beta + 4))
    /\ 1 <= t.
Proof.
  intros Hend M beta HM Hb.
  destruct (PASS (false :: repeat true (2 * M + 52)) (beta - 2) ltac:(lia))
    as [c1 [Hr1 Hs1]].
  rewrite (esc_bridge (2 * M + 52) (beta - 2)) in Hs1.
  destruct (ESC_ERA_LAW_52 Hend M beta HM ltac:(lia))
    as [n2 [c2 [pb [a [Hr2 [Hs2 Ha]]]]]].
  destruct (run_trans_sim _ _ _ _ _ _ Hr1 Hs1 Hr2) as [c2' [Hr HsT]].
  assert (Hs : cfg_sim c2' (rcsec (false :: repeat true (S a) ++ enc pb)
                                  (2 * beta + 2) [(1, 2)]))
    by (eapply cfg_sim_trans; eassumption).
  assert (Hfin : rcsec (false :: repeat true (S a) ++ enc pb)
                       (2 * beta + 2) [(1, 2)]
                 = entry_sec (false :: repeat true (S a) ++ enc pb)
                             (2 * beta + 4)).
  { unfold entry_sec.
    replace (2 * beta + 4 - 2) with (2 * beta + 2) by lia.
    reflexivity. }
  rewrite Hfin in Hs.
  exists (false :: repeat true (S a) ++ enc pb).
  eexists. exists c2'. split; [exact Hr |]. split; [exact Hs | lia].
Qed.
Lemma ESC_ITER_BIG8_52_step : TAIL2_END7 ->
  forall M beta, 616 <= M -> 4 <= beta ->
  loop_step (false :: repeat true (2 * M + 52)) beta.
Proof.
  intros Hend M beta HM Hb.
  destruct (ESC_ITER_BIG8_52 Hend M beta HM Hb) as [P' [t [c [Hr [Hs Ht]]]]].
  unfold loop_step.
  exists P', (2 * beta + 4), t, c.
  split; [exact Ht |]. split; [exact Hr |]. split; [exact Hs | lia].
Qed.

(* ----------------------------------------------------------------- *)
(* Part 4n (Phase 53): the same discharge modulo the strictly       *)
(* smaller core TAIL2_END8 (Grind21.v).  Phase 53 characterised     *)
(* the seventh re-descent of the TOP6 state (rocq/hsim53.py, ALL    *)
(* PASS): TOP6's front + GRIND7 + DIPGRIND (323286, 2(j - 323289))  *)
(* lands on the DIP7 spine, from which a FIXED 337-step parse       *)
(* CASCADE53 (arbitrary tail; 34 DIPGRIND levels, the largest       *)
(* being (23250, 128552) and (50436, 27674)) regrows the stack      *)
(* onto the TOP7 state                                              *)
(* HB [109099; 62236; 6030; 630; 191; 113; 33; 19; 0] 350961 1      *)
(* 646579 ((r7, 2) :: (1, 1) :: (1, 2)^(beta - 1)),                 *)
(* r7 = 2(j - 323289).  TOP7 closes for r7 = 2, 4, 6 outright and   *)
(* for 8 <= r7 <= 1293162 by CLEANG_even at counter 646578 (floor   *)
(* exactly r7 <= 1293162; the counter is again the shuttle moved    *)
(* into the counter slot by TUP2_1), so TAIL2_END7 is proved        *)
(* for 323290 <= j <= 969870.  For r7 >= 1293164 the GRIND8 pair    *)
(* takes the DIPDESC boundary an eighth time and the walk           *)
(* descends through an EIGHTH cascade (new constants again, not     *)
(* a periodic cycle); the residual is TAIL2_END8: the TOP7          *)
(* totality at r7 = 2j, j >= 646582.  Via TAIL2_END7_of53 +         *)
(* ESC_ERA_LAW_53 the ESC instances at every even R >= 1278 now     *)
(* rest on TAIL2_END8 alone.                                        *)
(* ----------------------------------------------------------------- *)

Lemma ESC_ITER_BIG8_53 : TAIL2_END8 ->
  forall M beta, 616 <= M -> 4 <= beta ->
  exists P' t c, run t (entry_sec (false :: repeat true (2 * M + 52)) beta) = Some c
    /\ cfg_sim c (entry_sec P' (2 * beta + 4))
    /\ 1 <= t.
Proof.
  intros Hend M beta HM Hb.
  destruct (PASS (false :: repeat true (2 * M + 52)) (beta - 2) ltac:(lia))
    as [c1 [Hr1 Hs1]].
  rewrite (esc_bridge (2 * M + 52) (beta - 2)) in Hs1.
  destruct (ESC_ERA_LAW_53 Hend M beta HM ltac:(lia))
    as [n2 [c2 [pb [a [Hr2 [Hs2 Ha]]]]]].
  destruct (run_trans_sim _ _ _ _ _ _ Hr1 Hs1 Hr2) as [c2' [Hr HsT]].
  assert (Hs : cfg_sim c2' (rcsec (false :: repeat true (S a) ++ enc pb)
                                  (2 * beta + 2) [(1, 2)]))
    by (eapply cfg_sim_trans; eassumption).
  assert (Hfin : rcsec (false :: repeat true (S a) ++ enc pb)
                       (2 * beta + 2) [(1, 2)]
                 = entry_sec (false :: repeat true (S a) ++ enc pb)
                             (2 * beta + 4)).
  { unfold entry_sec.
    replace (2 * beta + 4 - 2) with (2 * beta + 2) by lia.
    reflexivity. }
  rewrite Hfin in Hs.
  exists (false :: repeat true (S a) ++ enc pb).
  eexists. exists c2'. split; [exact Hr |]. split; [exact Hs | lia].
Qed.
Lemma ESC_ITER_BIG8_53_step : TAIL2_END8 ->
  forall M beta, 616 <= M -> 4 <= beta ->
  loop_step (false :: repeat true (2 * M + 52)) beta.
Proof.
  intros Hend M beta HM Hb.
  destruct (ESC_ITER_BIG8_53 Hend M beta HM Hb) as [P' [t [c [Hr [Hs Ht]]]]].
  unfold loop_step.
  exists P', (2 * beta + 4), t, c.
  split; [exact Ht |]. split; [exact Hr |]. split; [exact Hs | lia].
Qed.

(* ----------------------------------------------------------------- *)
(* Part 4o (Phase 54): the same discharge modulo the strictly       *)
(* smaller core TAIL2_END9 (Grind22.v).  Phase 54 characterised     *)
(* the eighth re-descent of the TOP7 state (rocq/hsim54.py, ALL     *)
(* PASS): TOP7's front + GRIND8 + DIPGRIND (646578, 2(j - 646581))  *)
(* lands on the DIP8 spine, from which a FIXED 176-step parse       *)
(* CASCADE54 (arbitrary tail; 16 DIPGRIND levels, the largest       *)
(* being (109097, 132761) and (12062, 26044)) regrows the stack     *)
(* onto the TOP8 state                                              *)
(* HB [135142; 27487; 14322; 1260; 147; 20; 0] 864782 1 1425923     *)
(* ((r8, 2) :: (1, 1) :: (1, 2)^(beta - 1)),                        *)
(* r8 = 2(j - 646581).  The frame SHRINKS from nine blocks to       *)
(* seven.  TOP8 closes for r8 = 2, 4, 6 outright and for            *)
(* 8 <= r8 <= 2851850 by CLEANG_even at counter 1425922 (floor      *)
(* exactly r8 <= 2851850; the counter is again the shuttle moved    *)
(* into the counter slot by TUP2_1), so TAIL2_END8 is proved        *)
(* for 646582 <= j <= 2072506.  For r8 >= 2851852 the GRIND9 pair   *)
(* takes the DIPDESC boundary a ninth time and the walk descends    *)
(* through a NINTH cascade (new constants again, not a periodic     *)
(* cycle); the residual is TAIL2_END9: the TOP8 totality at         *)
(* r8 = 2j, j >= 1425926.  Via TAIL2_END8_of54 + ESC_ERA_LAW_54     *)
(* the ESC instances at every even R >= 1278 now rest on            *)
(* TAIL2_END9 alone.                                                *)
(* ----------------------------------------------------------------- *)

Lemma ESC_ITER_BIG8_54 : TAIL2_END9 ->
  forall M beta, 616 <= M -> 4 <= beta ->
  exists P' t c, run t (entry_sec (false :: repeat true (2 * M + 52)) beta) = Some c
    /\ cfg_sim c (entry_sec P' (2 * beta + 4))
    /\ 1 <= t.
Proof.
  intros Hend M beta HM Hb.
  destruct (PASS (false :: repeat true (2 * M + 52)) (beta - 2) ltac:(lia))
    as [c1 [Hr1 Hs1]].
  rewrite (esc_bridge (2 * M + 52) (beta - 2)) in Hs1.
  destruct (ESC_ERA_LAW_54 Hend M beta HM ltac:(lia))
    as [n2 [c2 [pb [a [Hr2 [Hs2 Ha]]]]]].
  destruct (run_trans_sim _ _ _ _ _ _ Hr1 Hs1 Hr2) as [c2' [Hr HsT]].
  assert (Hs : cfg_sim c2' (rcsec (false :: repeat true (S a) ++ enc pb)
                                  (2 * beta + 2) [(1, 2)]))
    by (eapply cfg_sim_trans; eassumption).
  assert (Hfin : rcsec (false :: repeat true (S a) ++ enc pb)
                       (2 * beta + 2) [(1, 2)]
                 = entry_sec (false :: repeat true (S a) ++ enc pb)
                             (2 * beta + 4)).
  { unfold entry_sec.
    replace (2 * beta + 4 - 2) with (2 * beta + 2) by lia.
    reflexivity. }
  rewrite Hfin in Hs.
  exists (false :: repeat true (S a) ++ enc pb).
  eexists. exists c2'. split; [exact Hr |]. split; [exact Hs | lia].
Qed.
Lemma ESC_ITER_BIG8_54_step : TAIL2_END9 ->
  forall M beta, 616 <= M -> 4 <= beta ->
  loop_step (false :: repeat true (2 * M + 52)) beta.
Proof.
  intros Hend M beta HM Hb.
  destruct (ESC_ITER_BIG8_54 Hend M beta HM Hb) as [P' [t [c [Hr [Hs Ht]]]]].
  unfold loop_step.
  exists P', (2 * beta + 4), t, c.
  split; [exact Ht |]. split; [exact Hr |]. split; [exact Hs | lia].
Qed.

(* ----------------------------------------------------------------- *)
(* Part 4p (Phase 55): the same discharge modulo the strictly       *)
(* smaller core TAIL2_END10 (Grind23.v).  Phase 55 characterised    *)
(* the ninth re-descent of the TOP8 state (rocq/hsim55.py, ALL      *)
(* PASS): TOP8's front + GRIND9 + DIPGRIND (1425922, 2(j - 1425925)) *)
(* lands on the DIP9 spine, from which a FIXED 17-step parse        *)
(* CASCADE55 (arbitrary tail; a SINGLE DIPGRIND level,             *)
(* (135140, 594496) -- the shortest cascade of the tail chain so    *)
(* far) regrows the stack onto the TOP9 state                       *)
(* HB [297773; 149464; 1260; 147; 20; 0] 2020419 1 2851851          *)
(* ((r9, 2) :: (1, 1) :: (1, 2)^(beta - 1)),                        *)
(* r9 = 2(j - 1425925).  The frame SHRINKS from seven blocks to     *)
(* six.  TOP9 closes for r9 = 2, 4, 6 outright and for              *)
(* 8 <= r9 <= 5703706 by CLEANG_even at counter 2851850 (floor      *)
(* exactly r9 <= 5703706; the counter is again the shuttle moved    *)
(* into the counter slot by TUP2_1), so TAIL2_END9 is proved        *)
(* for 1425926 <= j <= 4277778 (TOP8 parameters).  For              *)
(* r9 >= 5703708 the GRIND10 pair takes the DIPDESC boundary a      *)
(* tenth time and the walk descends through a TENTH cascade (new    *)
(* constants again, not a periodic cycle); the residual is          *)
(* TAIL2_END10: the TOP9 totality at r9 = 2j, j >= 2851854 (TOP9    *)
(* parameters).  Via TAIL2_END9_of55 + ESC_ERA_LAW_55 the ESC       *)
(* instances at every even R >= 1278 now rest on TAIL2_END10        *)
(* alone.                                                           *)
(* ----------------------------------------------------------------- *)

Lemma ESC_ITER_BIG8_55 : TAIL2_END10 ->
  forall M beta, 616 <= M -> 4 <= beta ->
  exists P' t c, run t (entry_sec (false :: repeat true (2 * M + 52)) beta) = Some c
    /\ cfg_sim c (entry_sec P' (2 * beta + 4))
    /\ 1 <= t.
Proof.
  intros Hend M beta HM Hb.
  destruct (PASS (false :: repeat true (2 * M + 52)) (beta - 2) ltac:(lia))
    as [c1 [Hr1 Hs1]].
  rewrite (esc_bridge (2 * M + 52) (beta - 2)) in Hs1.
  destruct (ESC_ERA_LAW_55 Hend M beta HM ltac:(lia))
    as [n2 [c2 [pb [a [Hr2 [Hs2 Ha]]]]]].
  destruct (run_trans_sim _ _ _ _ _ _ Hr1 Hs1 Hr2) as [c2' [Hr HsT]].
  assert (Hs : cfg_sim c2' (rcsec (false :: repeat true (S a) ++ enc pb)
                                  (2 * beta + 2) [(1, 2)]))
    by (eapply cfg_sim_trans; eassumption).
  assert (Hfin : rcsec (false :: repeat true (S a) ++ enc pb)
                       (2 * beta + 2) [(1, 2)]
                 = entry_sec (false :: repeat true (S a) ++ enc pb)
                             (2 * beta + 4)).
  { unfold entry_sec.
    replace (2 * beta + 4 - 2) with (2 * beta + 2) by lia.
    reflexivity. }
  rewrite Hfin in Hs.
  exists (false :: repeat true (S a) ++ enc pb).
  eexists. exists c2'. split; [exact Hr |]. split; [exact Hs | lia].
Qed.
Lemma ESC_ITER_BIG8_55_step : TAIL2_END10 ->
  forall M beta, 616 <= M -> 4 <= beta ->
  loop_step (false :: repeat true (2 * M + 52)) beta.
Proof.
  intros Hend M beta HM Hb.
  destruct (ESC_ITER_BIG8_55 Hend M beta HM Hb) as [P' [t [c [Hr [Hs Ht]]]]].
  unfold loop_step.
  exists P', (2 * beta + 4), t, c.
  split; [exact Ht |]. split; [exact Hr |]. split; [exact Hs | lia].
Qed.

(* ----------------------------------------------------------------- *)
(* Part 4q (Phase 56): the same discharge modulo the strictly       *)
(* smaller core TAIL2_END11 (Grind24.v).  Phase 56 characterised    *)
(* the tenth re-descent of the TOP9 state (rocq/hsim56.py): TOP9's  *)
(* front + GRIND10 + DIPGRIND (2851850, 2(j - 2851853)) lands on    *)
(* the DIP10 spine, from which a FIXED 799-step parse CASCADE56     *)
(* (arbitrary tail; 81 DIPGRIND levels -- the LONGEST cascade of    *)
(* the tail chain so far, a full-stack unwind, in contrast to       *)
(* CASCADE55's 17 steps) regrows the stack onto the TOP10 state     *)
(* HB [652285; 206767; 138671; 25145; 13306; 4643; 2871; 335; 235;  *)
(* 42; 19] 4042956 1 5937475                                        *)
(* ((r10, 2) :: (1, 1) :: (1, 2)^(beta - 1)),                       *)
(* r10 = 2(j - 2851853).  The frame GROWS from six blocks to        *)
(* eleven.  TOP10 closes for r10 = 2, 4, 6 outright and for         *)
(* 8 <= r10 <= 11874954 by CLEANG_even at counter 5937474 (floor    *)
(* exactly r10 <= 11874954; the counter is again the shuttle moved  *)
(* into the counter slot by TUP2_1), so TAIL2_END10 is proved       *)
(* for 2851854 <= j <= 8789330 (TOP9 parameters).  For              *)
(* r10 >= 11874956 the GRIND11 pair takes the DIPDESC boundary an   *)
(* eleventh time and the walk descends through an ELEVENTH cascade  *)
(* (new constants again, not a periodic cycle); the residual is     *)
(* TAIL2_END11: the TOP10 totality at r10 = 2j, j >= 5937478        *)
(* (TOP10 parameters).  Via TAIL2_END10_of56 + ESC_ERA_LAW_56 the   *)
(* ESC instances at every even R >= 1278 now rest on TAIL2_END11    *)
(* alone.                                                           *)
(* ----------------------------------------------------------------- *)

Lemma ESC_ITER_BIG8_56 : TAIL2_END11 ->
  forall M beta, 616 <= M -> 4 <= beta ->
  exists P' t c, run t (entry_sec (false :: repeat true (2 * M + 52)) beta) = Some c
    /\ cfg_sim c (entry_sec P' (2 * beta + 4))
    /\ 1 <= t.
Proof.
  intros Hend M beta HM Hb.
  destruct (PASS (false :: repeat true (2 * M + 52)) (beta - 2) ltac:(lia))
    as [c1 [Hr1 Hs1]].
  rewrite (esc_bridge (2 * M + 52) (beta - 2)) in Hs1.
  destruct (ESC_ERA_LAW_56 Hend M beta HM ltac:(lia))
    as [n2 [c2 [pb [a [Hr2 [Hs2 Ha]]]]]].
  destruct (run_trans_sim _ _ _ _ _ _ Hr1 Hs1 Hr2) as [c2' [Hr HsT]].
  assert (Hs : cfg_sim c2' (rcsec (false :: repeat true (S a) ++ enc pb)
                                  (2 * beta + 2) [(1, 2)]))
    by (eapply cfg_sim_trans; eassumption).
  assert (Hfin : rcsec (false :: repeat true (S a) ++ enc pb)
                       (2 * beta + 2) [(1, 2)]
                 = entry_sec (false :: repeat true (S a) ++ enc pb)
                             (2 * beta + 4)).
  { unfold entry_sec.
    replace (2 * beta + 4 - 2) with (2 * beta + 2) by lia.
    reflexivity. }
  rewrite Hfin in Hs.
  exists (false :: repeat true (S a) ++ enc pb).
  eexists. exists c2'. split; [exact Hr |]. split; [exact Hs | lia].
Qed.
Lemma ESC_ITER_BIG8_56_step : TAIL2_END11 ->
  forall M beta, 616 <= M -> 4 <= beta ->
  loop_step (false :: repeat true (2 * M + 52)) beta.
Proof.
  intros Hend M beta HM Hb.
  destruct (ESC_ITER_BIG8_56 Hend M beta HM Hb) as [P' [t [c [Hr [Hs Ht]]]]].
  unfold loop_step.
  exists P', (2 * beta + 4), t, c.
  split; [exact Ht |]. split; [exact Hr |]. split; [exact Hs | lia].
Qed.

(* ----------------------------------------------------------------- *)
(* Part 4r (Phase 57): the same discharge modulo the strictly       *)
(* smaller core TAIL2_END12 (Grind25.v).  Phase 57 characterised    *)
(* the eleventh re-descent of the TOP10 state (rocq/hsim57.py):     *)
(* TOP10's front + GRIND11 + DIPGRIND (5937474, 2(j - 5937477))     *)
(* lands on the DIP11 spine, from which a FIXED 17-step parse       *)
(* CASCADE57 (arbitrary tail; a single DIPGRIND level -- SHORT      *)
(* again, the CASCADE55 pattern, in contrast to CASCADE56's 799     *)
(* steps) regrows the stack onto the TOP11 state                    *)
(* HB [1511339; 790956; 25145; 13306; 4643; 2871; 335; 235; 42; 19] *)
(* 8675859 1 11874955                                               *)
(* ((r11, 2) :: (1, 1) :: (1, 2)^(beta - 1)),                       *)
(* r11 = 2(j - 5937477).  The frame SHRINKS from eleven blocks to   *)
(* ten.  TOP11 closes for r11 = 2, 4, 6 outright and for            *)
(* 8 <= r11 <= 23749914 by CLEANG_even at counter 11874954 (floor   *)
(* exactly r11 <= 23749914; the counter is again the shuttle moved  *)
(* into the counter slot by TUP2_1), so TAIL2_END11 is proved       *)
(* for 5937478 <= j <= 17812434 (TOP10 parameters).  For            *)
(* r11 >= 23749916 the GRIND12 pair takes the DIPDESC boundary a    *)
(* twelfth time and the walk descends through a TWELFTH cascade     *)
(* (new constants again, not a periodic cycle); the residual is     *)
(* TAIL2_END12: the TOP11 totality at r11 = 2j, j >= 11874958       *)
(* (TOP11 parameters).  Via TAIL2_END11_of57 + ESC_ERA_LAW_57 the   *)
(* ESC instances at every even R >= 1278 now rest on TAIL2_END12    *)
(* alone.                                                           *)
(* ----------------------------------------------------------------- *)

Lemma ESC_ITER_BIG8_57 : TAIL2_END12 ->
  forall M beta, 616 <= M -> 4 <= beta ->
  exists P' t c, run t (entry_sec (false :: repeat true (2 * M + 52)) beta) = Some c
    /\ cfg_sim c (entry_sec P' (2 * beta + 4))
    /\ 1 <= t.
Proof.
  intros Hend M beta HM Hb.
  destruct (PASS (false :: repeat true (2 * M + 52)) (beta - 2) ltac:(lia))
    as [c1 [Hr1 Hs1]].
  rewrite (esc_bridge (2 * M + 52) (beta - 2)) in Hs1.
  destruct (ESC_ERA_LAW_57 Hend M beta HM ltac:(lia))
    as [n2 [c2 [pb [a [Hr2 [Hs2 Ha]]]]]].
  destruct (run_trans_sim _ _ _ _ _ _ Hr1 Hs1 Hr2) as [c2' [Hr HsT]].
  assert (Hs : cfg_sim c2' (rcsec (false :: repeat true (S a) ++ enc pb)
                                  (2 * beta + 2) [(1, 2)]))
    by (eapply cfg_sim_trans; eassumption).
  assert (Hfin : rcsec (false :: repeat true (S a) ++ enc pb)
                       (2 * beta + 2) [(1, 2)]
                 = entry_sec (false :: repeat true (S a) ++ enc pb)
                             (2 * beta + 4)).
  { unfold entry_sec.
    replace (2 * beta + 4 - 2) with (2 * beta + 2) by lia.
    reflexivity. }
  rewrite Hfin in Hs.
  exists (false :: repeat true (S a) ++ enc pb).
  eexists. exists c2'. split; [exact Hr |]. split; [exact Hs | lia].
Qed.
Lemma ESC_ITER_BIG8_57_step : TAIL2_END12 ->
  forall M beta, 616 <= M -> 4 <= beta ->
  loop_step (false :: repeat true (2 * M + 52)) beta.
Proof.
  intros Hend M beta HM Hb.
  destruct (ESC_ITER_BIG8_57 Hend M beta HM Hb) as [P' [t [c [Hr [Hs Ht]]]]].
  unfold loop_step.
  exists P', (2 * beta + 4), t, c.
  split; [exact Ht |]. split; [exact Hr |]. split; [exact Hs | lia].
Qed.

(* ----------------------------------------------------------------- *)
(* Part 4s (Phase 58): the same discharge modulo the strictly       *)
(* smaller core TAIL2_END13 (Grind26b.v).  Phase 58 characterised   *)
(* the twelfth re-descent of the TOP11 state (rocq/hsim58.py):      *)
(* TOP11's front + GRIND12 + DIPGRIND (11874954, 2(j - 11874957))   *)
(* lands on the DIP12 spine, from which a FIXED 490-step parse      *)
(* CASCADE58 (arbitrary tail; LONG again, the CASCADE56 pattern,    *)
(* in contrast to CASCADE57's 17 steps) regrows the stack onto      *)
(* the TOP12 state                                                  *)
(* HB [1523948; 426279; 308525; 58213; 30332; 931; 608; 77; 35;     *)
(* 20; 0] 14897638 1 29403093                                       *)
(* ((r12, 2) :: (1, 1) :: (1, 2)^(beta - 1)),                       *)
(* r12 = 2(j - 11874957).  The frame GROWS from ten blocks to       *)
(* eleven.  TOP12 closes for r12 = 2, 4, 6 outright and for         *)
(* 8 <= r12 <= 58806190 by CLEANG_even at counter 29403092 (floor   *)
(* exactly r12 <= 58806190; the counter is again the shuttle moved  *)
(* into the counter slot by TUP2_1), so TAIL2_END12 is proved       *)
(* for 11874958 <= j <= 41278052 (TOP11 parameters).  For           *)
(* r12 >= 58806192 the GRIND13 pair takes the DIPDESC boundary a    *)
(* thirteenth time and the walk descends through a THIRTEENTH       *)
(* cascade (new constants again, not a periodic cycle); the        *)
(* residual is TAIL2_END13: the TOP12 totality at r12 = 2j,         *)
(* j >= 29403096 (TOP12 parameters).  Via TAIL2_END12_of58 +        *)
(* ESC_ERA_LAW_58 the ESC instances at every even R >= 1278 now    *)
(* rest on TAIL2_END13 alone.                                       *)
(* ----------------------------------------------------------------- *)

Lemma ESC_ITER_BIG8_58 : TAIL2_END13 ->
  forall M beta, 616 <= M -> 4 <= beta ->
  exists P' t c, run t (entry_sec (false :: repeat true (2 * M + 52)) beta) = Some c
    /\ cfg_sim c (entry_sec P' (2 * beta + 4))
    /\ 1 <= t.
Proof.
  intros Hend M beta HM Hb.
  destruct (PASS (false :: repeat true (2 * M + 52)) (beta - 2) ltac:(lia))
    as [c1 [Hr1 Hs1]].
  rewrite (esc_bridge (2 * M + 52) (beta - 2)) in Hs1.
  destruct (ESC_ERA_LAW_58 Hend M beta HM ltac:(lia))
    as [n2 [c2 [pb [a [Hr2 [Hs2 Ha]]]]]].
  destruct (run_trans_sim _ _ _ _ _ _ Hr1 Hs1 Hr2) as [c2' [Hr HsT]].
  assert (Hs : cfg_sim c2' (rcsec (false :: repeat true (S a) ++ enc pb)
                                  (2 * beta + 2) [(1, 2)]))
    by (eapply cfg_sim_trans; eassumption).
  assert (Hfin : rcsec (false :: repeat true (S a) ++ enc pb)
                       (2 * beta + 2) [(1, 2)]
                 = entry_sec (false :: repeat true (S a) ++ enc pb)
                             (2 * beta + 4)).
  { unfold entry_sec.
    replace (2 * beta + 4 - 2) with (2 * beta + 2) by lia.
    reflexivity. }
  rewrite Hfin in Hs.
  exists (false :: repeat true (S a) ++ enc pb).
  eexists. exists c2'. split; [exact Hr |]. split; [exact Hs | lia].
Qed.
Lemma ESC_ITER_BIG8_58_step : TAIL2_END13 ->
  forall M beta, 616 <= M -> 4 <= beta ->
  loop_step (false :: repeat true (2 * M + 52)) beta.
Proof.
  intros Hend M beta HM Hb.
  destruct (ESC_ITER_BIG8_58 Hend M beta HM Hb) as [P' [t [c [Hr [Hs Ht]]]]].
  unfold loop_step.
  exists P', (2 * beta + 4), t, c.
  split; [exact Ht |]. split; [exact Hr |]. split; [exact Hs | lia].
Qed.

(* ----------------------------------------------------------------- *)
(* Part 4t (Phase 59): the same discharge modulo the strictly       *)
(* smaller core TAIL2_END14 (Grind27g.v).  Phase 59 characterised   *)
(* the thirteenth re-descent of the TOP12 state (rocq/hsim59.py):   *)
(* TOP12's front + GRIND13 + DIPGRIND (29403092, 2(j - 29403095))   *)
(* lands on the DIP13 spine, from which a FIXED 586-step parse    *)
(* CASCADE59 (arbitrary tail) regrows the stack onto the TOP13      *)
(* state                                                            *)
(* HB [7965811; 4012920; 308090; 49409; 7710; 1059; 199; 101; 0] 34304475 1 58806191                                            *)
(* ((r13, 2) :: (1, 1) :: (1, 2)^(beta - 1)),                       *)
(* r13 = 2(j - 29403095).  The frame is REPLACED, not grown:       *)
(* eleven blocks become nine (contrast Phase 58).  TOP13 closes    *)
(* for r13 = 2, 4, 6 outright                                       *)
(* and for 8 <= r13 <= 117612386 by CLEANG_even at counter 58806190    *)
(* (floor exactly r13 <= 117612386; the counter is again the shuttle  *)
(* moved into the counter slot by TUP2_1), so TAIL2_END13 is proved *)
(* for 29403096 <= j <= 88209288 (TOP12 parameters).  For               *)
(* r13 >= 117612388 the GRIND14 pair takes the DIPDESC boundary a *)
(* fourteenth time and the walk descends through a FOURTEENTH       *)
(* cascade (new constants again, not a periodic cycle); the         *)
(* residual is TAIL2_END14: the TOP13 totality at r13 = 2j,         *)
(* j >= 58806194 (TOP13 parameters).  Via TAIL2_END13_of59 +          *)
(* ESC_ERA_LAW_59 the ESC instances at every even R >= 1278 now     *)
(* rest on TAIL2_END14 alone.                                       *)
(* ----------------------------------------------------------------- *)

Lemma ESC_ITER_BIG8_59 : TAIL2_END14 ->
  forall M beta, 616 <= M -> 4 <= beta ->
  exists P' t c, run t (entry_sec (false :: repeat true (2 * M + 52)) beta) = Some c
    /\ cfg_sim c (entry_sec P' (2 * beta + 4))
    /\ 1 <= t.
Proof.
  intros Hend M beta HM Hb.
  destruct (PASS (false :: repeat true (2 * M + 52)) (beta - 2) ltac:(lia))
    as [c1 [Hr1 Hs1]].
  rewrite (esc_bridge (2 * M + 52) (beta - 2)) in Hs1.
  destruct (ESC_ERA_LAW_59 Hend M beta HM ltac:(lia))
    as [n2 [c2 [pb [a [Hr2 [Hs2 Ha]]]]]].
  destruct (run_trans_sim _ _ _ _ _ _ Hr1 Hs1 Hr2) as [c2' [Hr HsT]].
  assert (Hs : cfg_sim c2' (rcsec (false :: repeat true (S a) ++ enc pb)
                                  (2 * beta + 2) [(1, 2)]))
    by (eapply cfg_sim_trans; eassumption).
  assert (Hfin : rcsec (false :: repeat true (S a) ++ enc pb)
                       (2 * beta + 2) [(1, 2)]
                 = entry_sec (false :: repeat true (S a) ++ enc pb)
                             (2 * beta + 4)).
  { unfold entry_sec.
    replace (2 * beta + 4 - 2) with (2 * beta + 2) by lia.
    reflexivity. }
  rewrite Hfin in Hs.
  exists (false :: repeat true (S a) ++ enc pb).
  eexists. exists c2'. split; [exact Hr |]. split; [exact Hs | lia].
Qed.
Lemma ESC_ITER_BIG8_59_step : TAIL2_END14 ->
  forall M beta, 616 <= M -> 4 <= beta ->
  loop_step (false :: repeat true (2 * M + 52)) beta.
Proof.
  intros Hend M beta HM Hb.
  destruct (ESC_ITER_BIG8_59 Hend M beta HM Hb) as [P' [t [c [Hr [Hs Ht]]]]].
  unfold loop_step.
  exists P', (2 * beta + 4), t, c.
  split; [exact Ht |]. split; [exact Hr |]. split; [exact Hs | lia].
Qed.

(* ----------------------------------------------------------------- *)
(* Part 4u (Phase 60): the same discharge modulo the strictly       *)
(* smaller core TAIL2_END15 (Grind28p.v).  Phase 60 characterised  *)
(* the fourteenth re-descent of the TOP13 state (rocq/hsim60.py):  *)
(* TOP13's front + GRIND14 + DIPGRIND (58806190, 2(j - 58806193))  *)
(* lands on the DIP14 spine, from which a FIXED 663-step parse     *)
(* CASCADE60 (arbitrary tail) regrows the stack onto the TOP14     *)
(* state                                                            *)
(* HB [10126538; 1236011; 698173; 177445; 95640; 10129; 1243;      *)
(* 207; 19] 74737818 1 135985237                                    *)
(* ((r14, 2) :: (1, 1) :: (1, 2)^(beta - 1)),                      *)
(* r14 = 2(j - 58806193).  TOP14 closes for r14 = 2, 4, 6 outright *)
(* and for 8 <= r14 <= 271970478 by CLEANG_even at counter         *)
(* 135985236 (floor exactly r14 <= 271970478; the counter is again *)
(* the shuttle moved into the counter slot by TUP2_1), so          *)
(* TAIL2_END14 is proved for 58806194 <= j <= 194791432 (TOP13     *)
(* parameters).  For r14 >= 271970480 the GRIND15 pair takes the   *)
(* DIPDESC boundary a fifteenth time and the walk descends         *)
(* through a FIFTEENTH cascade (new constants again, not a         *)
(* periodic cycle); the residual is TAIL2_END15: the TOP14         *)
(* totality at r14 = 2j, j >= 135985240 (TOP14 parameters).  Via   *)
(* TAIL2_END14_of60 + ESC_ERA_LAW_60 the ESC instances at every    *)
(* even R >= 1278 now rest on TAIL2_END15 alone.                   *)
(* ----------------------------------------------------------------- *)

Lemma ESC_ITER_BIG8_60 : TAIL2_END15 ->
  forall M beta, 616 <= M -> 4 <= beta ->
  exists P' t c, run t (entry_sec (false :: repeat true (2 * M + 52)) beta) = Some c
    /\ cfg_sim c (entry_sec P' (2 * beta + 4))
    /\ 1 <= t.
Proof.
  intros Hend M beta HM Hb.
  destruct (PASS (false :: repeat true (2 * M + 52)) (beta - 2) ltac:(lia))
    as [c1 [Hr1 Hs1]].
  rewrite (esc_bridge (2 * M + 52) (beta - 2)) in Hs1.
  destruct (ESC_ERA_LAW_60 Hend M beta HM ltac:(lia))
    as [n2 [c2 [pb [a [Hr2 [Hs2 Ha]]]]]].
  destruct (run_trans_sim _ _ _ _ _ _ Hr1 Hs1 Hr2) as [c2' [Hr HsT]].
  assert (Hs : cfg_sim c2' (rcsec (false :: repeat true (S a) ++ enc pb)
                                  (2 * beta + 2) [(1, 2)]))
    by (eapply cfg_sim_trans; eassumption).
  assert (Hfin : rcsec (false :: repeat true (S a) ++ enc pb)
                       (2 * beta + 2) [(1, 2)]
                 = entry_sec (false :: repeat true (S a) ++ enc pb)
                             (2 * beta + 4)).
  { unfold entry_sec.
    replace (2 * beta + 4 - 2) with (2 * beta + 2) by lia.
    reflexivity. }
  rewrite Hfin in Hs.
  exists (false :: repeat true (S a) ++ enc pb).
  eexists. exists c2'. split; [exact Hr |]. split; [exact Hs | lia].
Qed.
Lemma ESC_ITER_BIG8_60_step : TAIL2_END15 ->
  forall M beta, 616 <= M -> 4 <= beta ->
  loop_step (false :: repeat true (2 * M + 52)) beta.
Proof.
  intros Hend M beta HM Hb.
  destruct (ESC_ITER_BIG8_60 Hend M beta HM Hb) as [P' [t [c [Hr [Hs Ht]]]]].
  unfold loop_step.
  exists P', (2 * beta + 4), t, c.
  split; [exact Ht |]. split; [exact Hr |]. split; [exact Hs | lia].
Qed.

(* ----------------------------------------------------------------- *)
(* Part 4v (Phase 61): the same discharge modulo the strictly       *)
(* smaller core TAIL2_END16 (Grind29p.v).  Phase 61 characterised  *)
(* the fifteenth re-descent of the TOP14 state (rocq/hsim61.py):   *)
(* TOP14's front + GRIND15 + DIPGRIND (135985236, 2(j - 135985239)) *)
(* lands on the DIP15 spine, from which a FIXED 1153-step parse      *)
(* CASCADE61 (arbitrary tail) regrows the stack onto the TOP15     *)
(* state                                                            *)
(* HB [47892099; 24915618; 1835911; 568849; 317482; 29175; 9907; 6375; 799; 475; 93; 58; 5] 147491795 1 271970479                                    *)
(* ((r15, 2) :: (1, 1) :: (1, 2)^(beta - 1)),                      *)
(* r15 = 2(j - 135985239).  TOP15 closes for r15 = 2, 4, 6         *)
(* outright and for 8 <= r15 <= 543940962 by CLEANG_even at counter       *)
(* 271970478 (floor exactly r15 <= 543940962; the counter is again the shuttle   *)
(* moved into the counter slot by TUP2_1), so TAIL2_END15 is       *)
(* proved for 135985240 <= j <= 407955720 (TOP14 parameters).  For        *)
(* r15 >= 543940964 the GRIND16 pair takes the DIPDESC boundary a         *)
(* sixteenth time and the walk descends through a SIXTEENTH        *)
(* cascade (new constants again, not a periodic cycle); the        *)
(* residual is TAIL2_END16: the TOP15 totality at r15 = 2j,        *)
(* j >= 271970482 (TOP15 parameters).  Via TAIL2_END15_of61 +             *)
(* ESC_ERA_LAW_61 the ESC instances at every even R >= 1278 now    *)
(* rest on TAIL2_END16 alone.                                      *)
(* ----------------------------------------------------------------- *)

Lemma ESC_ITER_BIG8_61 : TAIL2_END16 ->
  forall M beta, 616 <= M -> 4 <= beta ->
  exists P' t c, run t (entry_sec (false :: repeat true (2 * M + 52)) beta) = Some c
    /\ cfg_sim c (entry_sec P' (2 * beta + 4))
    /\ 1 <= t.
Proof.
  intros Hend M beta HM Hb.
  destruct (PASS (false :: repeat true (2 * M + 52)) (beta - 2) ltac:(lia))
    as [c1 [Hr1 Hs1]].
  rewrite (esc_bridge (2 * M + 52) (beta - 2)) in Hs1.
  destruct (ESC_ERA_LAW_61 Hend M beta HM ltac:(lia))
    as [n2 [c2 [pb [a [Hr2 [Hs2 Ha]]]]]].
  destruct (run_trans_sim _ _ _ _ _ _ Hr1 Hs1 Hr2) as [c2' [Hr HsT]].
  assert (Hs : cfg_sim c2' (rcsec (false :: repeat true (S a) ++ enc pb)
                                  (2 * beta + 2) [(1, 2)]))
    by (eapply cfg_sim_trans; eassumption).
  assert (Hfin : rcsec (false :: repeat true (S a) ++ enc pb)
                       (2 * beta + 2) [(1, 2)]
                 = entry_sec (false :: repeat true (S a) ++ enc pb)
                             (2 * beta + 4)).
  { unfold entry_sec.
    replace (2 * beta + 4 - 2) with (2 * beta + 2) by lia.
    reflexivity. }
  rewrite Hfin in Hs.
  exists (false :: repeat true (S a) ++ enc pb).
  eexists. exists c2'. split; [exact Hr |]. split; [exact Hs | lia].
Qed.
Lemma ESC_ITER_BIG8_61_step : TAIL2_END16 ->
  forall M beta, 616 <= M -> 4 <= beta ->
  loop_step (false :: repeat true (2 * M + 52)) beta.
Proof.
  intros Hend M beta HM Hb.
  destruct (ESC_ITER_BIG8_61 Hend M beta HM Hb) as [P' [t [c [Hr [Hs Ht]]]]].
  unfold loop_step.
  exists P', (2 * beta + 4), t, c.
  split; [exact Ht |]. split; [exact Hr |]. split; [exact Hs | lia].
Qed.

(* ----------------------------------------------------------------- *)
(* Part 4w (Phase 62): the same discharge modulo the strictly       *)
(* smaller core TAIL2_END17 (Grind30p.v).  Phase 62 characterised  *)
(* the sixteenth re-descent of the TOP15 state (rocq/hsim62.py):   *)
(* TOP15's front + GRIND16 + DIPGRIND (271970478, 2(j - 271970481)) *)
(* lands on the DIP16 spine, from which a FIXED 750-step parse      *)
(* CASCADE62 (arbitrary tail) regrows the stack onto the TOP16     *)
(* state                                                            *)
(* HB [60654542; 9546949; 4860546; 349423; 101323; 57668; 5526; 626; 189; 112; 33; 19; 0] 367754682 1 595648557                                    *)
(* ((r16, 2) :: (1, 1) :: (1, 2)^(beta - 1)),                      *)
(* r16 = 2(j - 271970481).  TOP16 closes for r16 = 2, 4, 6         *)
(* outright and for 8 <= r16 <= 1191297118 by CLEANG_even at counter       *)
(* 595648556 (floor exactly r16 <= 1191297118; the counter is again the shuttle   *)
(* moved into the counter slot by TUP2_1), so TAIL2_END16 is       *)
(* proved for 271970482 <= j <= 867619040 (TOP15 parameters).  For        *)
(* r16 >= 1191297120 the GRIND17 pair takes the DIPDESC boundary a         *)
(* seventeenth time and the walk descends through a SEVENTEENTH    *)
(* cascade (new constants again, not a periodic cycle); the        *)
(* residual is TAIL2_END17: the TOP16 totality at r16 = 2j,        *)
(* j >= 595648560 (TOP16 parameters).  Via TAIL2_END16_of62 +             *)
(* ESC_ERA_LAW_62 the ESC instances at every even R >= 1278 now    *)
(* rest on TAIL2_END17 alone.                                      *)
(* ----------------------------------------------------------------- *)

Lemma ESC_ITER_BIG8_62 : TAIL2_END17 ->
  forall M beta, 616 <= M -> 4 <= beta ->
  exists P' t c, run t (entry_sec (false :: repeat true (2 * M + 52)) beta) = Some c
    /\ cfg_sim c (entry_sec P' (2 * beta + 4))
    /\ 1 <= t.
Proof.
  intros Hend M beta HM Hb.
  destruct (PASS (false :: repeat true (2 * M + 52)) (beta - 2) ltac:(lia))
    as [c1 [Hr1 Hs1]].
  rewrite (esc_bridge (2 * M + 52) (beta - 2)) in Hs1.
  destruct (ESC_ERA_LAW_62 Hend M beta HM ltac:(lia))
    as [n2 [c2 [pb [a [Hr2 [Hs2 Ha]]]]]].
  destruct (run_trans_sim _ _ _ _ _ _ Hr1 Hs1 Hr2) as [c2' [Hr HsT]].
  assert (Hs : cfg_sim c2' (rcsec (false :: repeat true (S a) ++ enc pb)
                                  (2 * beta + 2) [(1, 2)]))
    by (eapply cfg_sim_trans; eassumption).
  assert (Hfin : rcsec (false :: repeat true (S a) ++ enc pb)
                       (2 * beta + 2) [(1, 2)]
                 = entry_sec (false :: repeat true (S a) ++ enc pb)
                             (2 * beta + 4)).
  { unfold entry_sec.
    replace (2 * beta + 4 - 2) with (2 * beta + 2) by lia.
    reflexivity. }
  rewrite Hfin in Hs.
  exists (false :: repeat true (S a) ++ enc pb).
  eexists. exists c2'. split; [exact Hr |]. split; [exact Hs | lia].
Qed.
Lemma ESC_ITER_BIG8_62_step : TAIL2_END17 ->
  forall M beta, 616 <= M -> 4 <= beta ->
  loop_step (false :: repeat true (2 * M + 52)) beta.
Proof.
  intros Hend M beta HM Hb.
  destruct (ESC_ITER_BIG8_62 Hend M beta HM Hb) as [P' [t [c [Hr [Hs Ht]]]]].
  unfold loop_step.
  exists P', (2 * beta + 4), t, c.
  split; [exact Ht |]. split; [exact Hr |]. split; [exact Hs | lia].
Qed.

(* ----------------------------------------------------------------- *)
(* Part 4x (Phase 63): the same discharge modulo the strictly       *)
(* smaller core TAIL2_END18 (Grind31p.v).  Phase 63 characterised  *)
(* the seventeenth re-descent of the TOP16 state (rocq/hsim63.py): *)
(* TOP16's front + GRIND17 + DIPGRIND (595648556, 2(j - 595648559)) *)
(* lands on the DIP17 spine, from which a FIXED 17-step parse      *)
(* CASCADE63 (arbitrary tail) regrows the stack onto the TOP17     *)
(* state                                                            *)
(* HB [130856035; 65515088; 349423; 101323; 57668; 5526; 626; 189; 112; 33; 19; 0] 842094153 1 1191297119                                    *)
(* ((r17, 2) :: (1, 1) :: (1, 2)^(beta - 1)),                      *)
(* r17 = 2(j - 595648559).  TOP17 closes for r17 = 2, 4, 6         *)
(* outright and for 8 <= r17 <= 2382594242 by CLEANG_even at counter       *)
(* 1191297118 (floor exactly r17 <= 2382594242; the counter is again the shuttle   *)
(* moved into the counter slot by TUP2_1), so TAIL2_END17 is       *)
(* proved for 595648560 <= j <= 1786945680 (TOP16 parameters).  For        *)
(* r17 >= 2382594244 the GRIND18 pair takes the DIPDESC boundary an         *)
(* eighteenth time and the walk descends through an EIGHTEENTH     *)
(* cascade (new constants again, not a periodic cycle); the        *)
(* residual is TAIL2_END18: the TOP17 totality at r17 = 2j,        *)
(* j >= 1191297122 (TOP17 parameters).  Via TAIL2_END17_of63 +             *)
(* ESC_ERA_LAW_63 the ESC instances at every even R >= 1278 now    *)
(* rest on TAIL2_END18 alone.                                      *)
(* ----------------------------------------------------------------- *)

Lemma ESC_ITER_BIG8_63 : TAIL2_END18 ->
  forall M beta, 616 <= M -> 4 <= beta ->
  exists P' t c, run t (entry_sec (false :: repeat true (2 * M + 52)) beta) = Some c
    /\ cfg_sim c (entry_sec P' (2 * beta + 4))
    /\ 1 <= t.
Proof.
  intros Hend M beta HM Hb.
  destruct (PASS (false :: repeat true (2 * M + 52)) (beta - 2) ltac:(lia))
    as [c1 [Hr1 Hs1]].
  rewrite (esc_bridge (2 * M + 52) (beta - 2)) in Hs1.
  destruct (ESC_ERA_LAW_63 Hend M beta HM ltac:(lia))
    as [n2 [c2 [pb [a [Hr2 [Hs2 Ha]]]]]].
  destruct (run_trans_sim _ _ _ _ _ _ Hr1 Hs1 Hr2) as [c2' [Hr HsT]].
  assert (Hs : cfg_sim c2' (rcsec (false :: repeat true (S a) ++ enc pb)
                                  (2 * beta + 2) [(1, 2)]))
    by (eapply cfg_sim_trans; eassumption).
  assert (Hfin : rcsec (false :: repeat true (S a) ++ enc pb)
                       (2 * beta + 2) [(1, 2)]
                 = entry_sec (false :: repeat true (S a) ++ enc pb)
                             (2 * beta + 4)).
  { unfold entry_sec.
    replace (2 * beta + 4 - 2) with (2 * beta + 2) by lia.
    reflexivity. }
  rewrite Hfin in Hs.
  exists (false :: repeat true (S a) ++ enc pb).
  eexists. exists c2'. split; [exact Hr |]. split; [exact Hs | lia].
Qed.
Lemma ESC_ITER_BIG8_63_step : TAIL2_END18 ->
  forall M beta, 616 <= M -> 4 <= beta ->
  loop_step (false :: repeat true (2 * M + 52)) beta.
Proof.
  intros Hend M beta HM Hb.
  destruct (ESC_ITER_BIG8_63 Hend M beta HM Hb) as [P' [t [c [Hr [Hs Ht]]]]].
  unfold loop_step.
  exists P', (2 * beta + 4), t, c.
  split; [exact Ht |]. split; [exact Hr |]. split; [exact Hs | lia].
Qed.

(* ----------------------------------------------------------------- *)
(* Part 4y (Phase 64): the same discharge modulo the strictly       *)
(* smaller core TAIL2_END19 (Grind32p.v).  Phase 64 characterised  *)
(* the eighteenth re-descent of the TOP17 state (rocq/hsim64.py): *)
(* TOP17's front + GRIND18 + DIPGRIND (1191297118, 2(j - 1191297121)) *)
(* lands on the DIP18 spine, from which a FIXED 3081-step parse    *)
(* CASCADE64 (arbitrary tail) regrows the stack onto the TOP18     *)
(* state                                                            *)
(* HB [335853941; 68161605; 37351354; 9823275; 5805225; 994087; 525874; 62734; 13141; 6734; 532; 64; 5] 1714721272 1 2439552173                                    *)
(* ((r18, 2) :: (1, 1) :: (1, 2)^(beta - 1)),                      *)
(* r18 = 2(j - 1191297121).  The TOP18 frame GREW by one block     *)
(* against TOP17 (13 blocks against 12).  TOP18 closes for         *)
(* r18 = 2, 4, 6 outright and for 8 <= r18 <= 4879104350 by        *)
(* CLEANG_even at counter 2439552172 (floor exactly r18 <=         *)
(* 4879104350; the counter is again the shuttle moved into the     *)
(* counter slot by TUP2_1), so TAIL2_END18 is proved for           *)
(* 1191297122 <= j <= 3650849296 (TOP17 parameters).  For          *)
(* r18 >= 4879104352 the GRIND19 pair takes the DIPDESC boundary a *)
(* nineteenth time and the walk descends through a NINETEENTH      *)
(* cascade (new constants again, not a periodic cycle); the        *)
(* residual is TAIL2_END19: the TOP18 totality at r18 = 2j,        *)
(* j >= 2439552176 (TOP18 parameters).  Via TAIL2_END18_of64 +     *)
(* ESC_ERA_LAW_64 the ESC instances at every even R >= 1278 now    *)
(* rest on TAIL2_END19 alone.                                      *)
(* ----------------------------------------------------------------- *)

Lemma ESC_ITER_BIG8_64 : TAIL2_END19 ->
  forall M beta, 616 <= M -> 4 <= beta ->
  exists P' t c, run t (entry_sec (false :: repeat true (2 * M + 52)) beta) = Some c
    /\ cfg_sim c (entry_sec P' (2 * beta + 4))
    /\ 1 <= t.
Proof.
  intros Hend M beta HM Hb.
  destruct (PASS (false :: repeat true (2 * M + 52)) (beta - 2) ltac:(lia))
    as [c1 [Hr1 Hs1]].
  rewrite (esc_bridge (2 * M + 52) (beta - 2)) in Hs1.
  destruct (ESC_ERA_LAW_64 Hend M beta HM ltac:(lia))
    as [n2 [c2 [pb [a [Hr2 [Hs2 Ha]]]]]].
  destruct (run_trans_sim _ _ _ _ _ _ Hr1 Hs1 Hr2) as [c2' [Hr HsT]].
  assert (Hs : cfg_sim c2' (rcsec (false :: repeat true (S a) ++ enc pb)
                                  (2 * beta + 2) [(1, 2)]))
    by (eapply cfg_sim_trans; eassumption).
  assert (Hfin : rcsec (false :: repeat true (S a) ++ enc pb)
                       (2 * beta + 2) [(1, 2)]
                 = entry_sec (false :: repeat true (S a) ++ enc pb)
                             (2 * beta + 4)).
  { unfold entry_sec.
    replace (2 * beta + 4 - 2) with (2 * beta + 2) by lia.
    reflexivity. }
  rewrite Hfin in Hs.
  exists (false :: repeat true (S a) ++ enc pb).
  eexists. exists c2'. split; [exact Hr |]. split; [exact Hs | lia].
Qed.
Lemma ESC_ITER_BIG8_64_step : TAIL2_END19 ->
  forall M beta, 616 <= M -> 4 <= beta ->
  loop_step (false :: repeat true (2 * M + 52)) beta.
Proof.
  intros Hend M beta HM Hb.
  destruct (ESC_ITER_BIG8_64 Hend M beta HM Hb) as [P' [t [c [Hr [Hs Ht]]]]].
  unfold loop_step.
  exists P', (2 * beta + 4), t, c.
  split; [exact Ht |]. split; [exact Hr |]. split; [exact Hs | lia].
Qed.

(* ============================================================ *)
(* Part 4z (Phase 65): the same discharge modulo the strictly   *)
(* smaller core TAIL2_END20 (Grind33p.v).  Phase 65             *)
(* characterised the nineteenth re-descent of the TOP18 state   *)
(* (rocq/hsim65.py): TOP18's front + GRIND19 + DIPGRIND         *)
(* (2439552172, 2(j - 2439552175)) lands on the DIP19 spine,     *)
(* from which a FIXED 17-step parse CASCADE65 (arbitrary tail;  *)
(* the same label sequence as CASCADE63) regrows the stack onto *)
(* the TOP19 state                                              *)
(* HB [739869489; 373205295; 9823275; 5805225; 994087; 525874; 62734; 13141; 6734; 532; 64; 5] 3482565561 1 4879104351 *)
(* ((r19, 2) :: (1, 1) :: (1, 2)^(beta - 1)),                   *)
(* r19 = 2(j - 2439552175).  The TOP19 frame SHRANK by one      *)
(* block against TOP18 (12 blocks against 13).  TOP19 closes    *)
(* for r19 = 2, 4, 6 outright and for 8 <= r19 <= 9758208706    *)
(* by CLEANG_even at counter 4879104350, so TAIL2_END19 is      *)
(* proved for 2439552176 <= j <= 7318656528 (TOP18 parameters). *)
(* For r19 >= 9758208708 the GRIND20 pair takes the DIPDESC     *)
(* boundary a twentieth time and the walk descends through a    *)
(* TWENTIETH cascade (new constants again, not a periodic       *)
(* cycle); the residual is TAIL2_END20: the TOP19 totality at   *)
(* r19 = 2j, j >= 4879104354 (TOP19 parameters).  Via           *)
(* TAIL2_END19_of65 + ESC_ERA_LAW_65 the ESC instances at       *)
(* every even R >= 1278 now rest on TAIL2_END20 alone.          *)
(*                                                              *)
(* NOTE (wrap-up fix): as first patched, this part stated the   *)
(* two lemmas in an hsteps form over R / Nat.Even R and applied *)
(* ESC_ERA_LAW_65 (a run-form statement) directly -- it did     *)
(* not compile.  The pair below mirrors Part 4y's form exactly. *)
(* ============================================================ *)

Lemma ESC_ITER_BIG8_65 : TAIL2_END20 ->
  forall M beta, 616 <= M -> 4 <= beta ->
  exists P' t c, run t (entry_sec (false :: repeat true (2 * M + 52)) beta) = Some c
    /\ cfg_sim c (entry_sec P' (2 * beta + 4))
    /\ 1 <= t.
Proof.
  intros Hend M beta HM Hb.
  destruct (PASS (false :: repeat true (2 * M + 52)) (beta - 2) ltac:(lia))
    as [c1 [Hr1 Hs1]].
  rewrite (esc_bridge (2 * M + 52) (beta - 2)) in Hs1.
  destruct (ESC_ERA_LAW_65 Hend M beta HM ltac:(lia))
    as [n2 [c2 [pb [a [Hr2 [Hs2 Ha]]]]]].
  destruct (run_trans_sim _ _ _ _ _ _ Hr1 Hs1 Hr2) as [c2' [Hr HsT]].
  assert (Hs : cfg_sim c2' (rcsec (false :: repeat true (S a) ++ enc pb)
                                  (2 * beta + 2) [(1, 2)]))
    by (eapply cfg_sim_trans; eassumption).
  assert (Hfin : rcsec (false :: repeat true (S a) ++ enc pb)
                       (2 * beta + 2) [(1, 2)]
                 = entry_sec (false :: repeat true (S a) ++ enc pb)
                             (2 * beta + 4)).
  { unfold entry_sec.
    replace (2 * beta + 4 - 2) with (2 * beta + 2) by lia.
    reflexivity. }
  rewrite Hfin in Hs.
  exists (false :: repeat true (S a) ++ enc pb).
  eexists. exists c2'. split; [exact Hr |]. split; [exact Hs | lia].
Qed.
Lemma ESC_ITER_BIG8_65_step : TAIL2_END20 ->
  forall M beta, 616 <= M -> 4 <= beta ->
  loop_step (false :: repeat true (2 * M + 52)) beta.
Proof.
  intros Hend M beta HM Hb.
  destruct (ESC_ITER_BIG8_65 Hend M beta HM Hb) as [P' [t [c [Hr [Hs Ht]]]]].
  unfold loop_step.
  exists P', (2 * beta + 4), t, c.
  split; [exact Ht |]. split; [exact Hr |]. split; [exact Hs | lia].
Qed.

(* ============================================================ *)
(* Part 4aa (Phase 66): the same discharge modulo the strictly  *)
(* smaller core TAIL2_END21 (Grind34p.v).  Phase 66             *)
(* characterised the twentieth re-descent of the TOP19 state    *)
(* (rocq/hsim66.py): TOP19's front + GRIND20 + DIPGRIND         *)
(* (4879104350, 2(j - 4879104353)) lands on the DIP20 spine,     *)
(* from which a FIXED 2539-step parse CASCADE66 (arbitrary      *)
(* tail) regrows the stack onto the TOP20 state                 *)
(* HB [842830717; 63025383; 11807027; 7507436; 852443; 349099; 218947; 24705; 16550; 2582; 921; 608; 83; 33; 19; 0] 6562513644 1 11761035287 *)
(* ((r20, 2) :: (1, 1) :: (1, 2)^(beta - 1)),                   *)
(* r20 = 2(j - 4879104353).  The TOP20 frame GREW by four       *)
(* blocks against TOP19 (16 blocks against 12).  TOP20 closes   *)
(* for r20 = 2, 4, 6 outright and for 8 <= r20 <= 23522070578   *)
(* by CLEANG_even at counter 11761035286, so TAIL2_END20 is     *)
(* proved for 4879104354 <= j <= 16640139642 (TOP19             *)
(* parameters).  For r20 >= 23522070580 the GRIND21 pair takes  *)
(* the DIPDESC boundary a twenty-first time and the walk        *)
(* descends through a TWENTY-FIRST cascade (new constants       *)
(* again, not a periodic cycle); the residual is TAIL2_END21:   *)
(* the TOP20 totality at r20 = 2j, j >= 11761035290 (TOP20       *)
(* parameters).  Via TAIL2_END20_of66 + ESC_ERA_LAW_66 the ESC  *)
(* instances at every even R >= 1278 now rest on TAIL2_END21    *)
(* alone.                                                       *)
(* ============================================================ *)

Lemma ESC_ITER_BIG8_66 : TAIL2_END21 ->
  forall M beta, 616 <= M -> 4 <= beta ->
  exists P' t c, run t (entry_sec (false :: repeat true (2 * M + 52)) beta) = Some c
    /\ cfg_sim c (entry_sec P' (2 * beta + 4))
    /\ 1 <= t.
Proof.
  intros Hend M beta HM Hb.
  destruct (PASS (false :: repeat true (2 * M + 52)) (beta - 2) ltac:(lia))
    as [c1 [Hr1 Hs1]].
  rewrite (esc_bridge (2 * M + 52) (beta - 2)) in Hs1.
  destruct (ESC_ERA_LAW_66 Hend M beta HM ltac:(lia))
    as [n2 [c2 [pb [a [Hr2 [Hs2 Ha]]]]]].
  destruct (run_trans_sim _ _ _ _ _ _ Hr1 Hs1 Hr2) as [c2' [Hr HsT]].
  assert (Hs : cfg_sim c2' (rcsec (false :: repeat true (S a) ++ enc pb)
                                  (2 * beta + 2) [(1, 2)]))
    by (eapply cfg_sim_trans; eassumption).
  assert (Hfin : rcsec (false :: repeat true (S a) ++ enc pb)
                       (2 * beta + 2) [(1, 2)]
                 = entry_sec (false :: repeat true (S a) ++ enc pb)
                             (2 * beta + 4)).
  { unfold entry_sec.
    replace (2 * beta + 4 - 2) with (2 * beta + 2) by lia.
    reflexivity. }
  rewrite Hfin in Hs.
  exists (false :: repeat true (S a) ++ enc pb).
  eexists. exists c2'. split; [exact Hr |]. split; [exact Hs | lia].
Qed.
Lemma ESC_ITER_BIG8_66_step : TAIL2_END21 ->
  forall M beta, 616 <= M -> 4 <= beta ->
  loop_step (false :: repeat true (2 * M + 52)) beta.
Proof.
  intros Hend M beta HM Hb.
  destruct (ESC_ITER_BIG8_66 Hend M beta HM Hb) as [P' [t [c [Hr [Hs Ht]]]]].
  unfold loop_step.
  exists P', (2 * beta + 4), t, c.
  split; [exact Ht |]. split; [exact Hr |]. split; [exact Hs | lia].
Qed.

(* ============================================================ *)
(* Part 4ab (Phase 67): the same discharge modulo the strictly  *)
(* smaller core TAIL2_END22 (Grind35p.v).  Phase 67             *)
(* characterised the twenty-first re-descent of the TOP20 state *)
(* (rocq/hsim67.py): TOP20's front + GRIND21 + DIPGRIND         *)
(* (11761035286, 2(j - 11761035289)) lands on the DIP21 spine,   *)
(* from which a FIXED 3741-step parse CASCADE67 (arbitrary      *)
(* tail) regrows the stack onto the TOP21 state                 *)
(* HB [3801089625; 2024837306; 194603524; 34706888; 5914039; 766483; 450144; 65401; 9011; 1391; 225; 48; 5] 13187741965 1 23522070579 *)
(* ((r21, 2) :: (1, 1) :: (1, 2)^(beta - 1)),                   *)
(* r21 = 2(j - 11761035289).  The TOP21 frame SHRANK by three   *)
(* blocks against TOP20 (13 blocks against 16).  TOP21 closes   *)
(* for r21 = 2, 4, 6 outright and for 8 <= r21 <= 47044141162   *)
(* by CLEANG_even at counter 23522070578, so TAIL2_END21 is     *)
(* proved for 11761035290 <= j <= 35283105870 (TOP20            *)
(* parameters).  For r21 >= 47044141164 the GRIND22 pair takes  *)
(* the DIPDESC boundary a twenty-second time and the walk       *)
(* descends through a TWENTY-SECOND cascade (new constants      *)
(* again, not a periodic cycle); the residual is TAIL2_END22:   *)
(* the TOP21 totality at r21 = 2j, j >= 23522070582 (TOP21       *)
(* parameters).  Via TAIL2_END21_of67 + ESC_ERA_LAW_67 the ESC  *)
(* instances at every even R >= 1278 now rest on TAIL2_END22    *)
(* alone.                                                       *)
(* ============================================================ *)

Lemma ESC_ITER_BIG8_67 : TAIL2_END22 ->
  forall M beta, 616 <= M -> 4 <= beta ->
  exists P' t c, run t (entry_sec (false :: repeat true (2 * M + 52)) beta) = Some c
    /\ cfg_sim c (entry_sec P' (2 * beta + 4))
    /\ 1 <= t.
Proof.
  intros Hend M beta HM Hb.
  destruct (PASS (false :: repeat true (2 * M + 52)) (beta - 2) ltac:(lia))
    as [c1 [Hr1 Hs1]].
  rewrite (esc_bridge (2 * M + 52) (beta - 2)) in Hs1.
  destruct (ESC_ERA_LAW_67 Hend M beta HM ltac:(lia))
    as [n2 [c2 [pb [a [Hr2 [Hs2 Ha]]]]]].
  destruct (run_trans_sim _ _ _ _ _ _ Hr1 Hs1 Hr2) as [c2' [Hr HsT]].
  assert (Hs : cfg_sim c2' (rcsec (false :: repeat true (S a) ++ enc pb)
                                  (2 * beta + 2) [(1, 2)]))
    by (eapply cfg_sim_trans; eassumption).
  assert (Hfin : rcsec (false :: repeat true (S a) ++ enc pb)
                       (2 * beta + 2) [(1, 2)]
                 = entry_sec (false :: repeat true (S a) ++ enc pb)
                             (2 * beta + 4)).
  { unfold entry_sec.
    replace (2 * beta + 4 - 2) with (2 * beta + 2) by lia.
    reflexivity. }
  rewrite Hfin in Hs.
  exists (false :: repeat true (S a) ++ enc pb).
  eexists. exists c2'. split; [exact Hr |]. split; [exact Hs | lia].
Qed.
Lemma ESC_ITER_BIG8_67_step : TAIL2_END22 ->
  forall M beta, 616 <= M -> 4 <= beta ->
  loop_step (false :: repeat true (2 * M + 52)) beta.
Proof.
  intros Hend M beta HM Hb.
  destruct (ESC_ITER_BIG8_67 Hend M beta HM Hb) as [P' [t [c [Hr [Hs Ht]]]]].
  unfold loop_step.
  exists P', (2 * beta + 4), t, c.
  split; [exact Ht |]. split; [exact Hr |]. split; [exact Hs | lia].
Qed.

(* ============================================================ *)
(* Part 4ac (Phase 68): the same discharge modulo the strictly  *)
(* smaller core TAIL2_END23 (Grind36p.v).  Phase 68             *)
(* characterised the twenty-second re-descent of the TOP21      *)
(* state (rocq/hsim68.py): TOP21's front + GRIND22 + DIPGRIND   *)
(* (23522070578, 2(j - 23522070581)) lands on the DIP22 spine,   *)
(* from which a FIXED 3558-step parse CASCADE68 (arbitrary      *)
(* tail) regrows the stack onto the TOP22 state                 *)
(* HB [4658305774; 799795985; 506611408; 65147335; 18363891; 10856905; 1852879; 1143805; 224399; 127988; 12326; 1234; 407; 257; 35; 20; 0] 31124249834 1 52629703875 *)
(* ((r22, 2) :: (1, 1) :: (1, 2)^(beta - 1)),                   *)
(* r22 = 2(j - 23522070581).  The TOP22 frame GREW by four      *)
(* blocks against TOP21 (17 blocks against 13).  TOP22 closes   *)
(* for r22 = 2, 4, 6 outright and for 8 <= r22 <= 105259407754  *)
(* by CLEANG_even at counter 52629703874, so TAIL2_END22 is     *)
(* proved for 23522070582 <= j <= 76151774458 (TOP21            *)
(* parameters).  For r22 >= 105259407756 the GRIND23 pair       *)
(* takes the DIPDESC boundary a twenty-third time and the walk  *)
(* descends through a TWENTY-THIRD cascade (new constants       *)
(* again, not a periodic cycle); the residual is TAIL2_END23:   *)
(* the TOP22 totality at r22 = 2j, j >= 52629703878 (TOP22       *)
(* parameters).  Via TAIL2_END22_of68 + ESC_ERA_LAW_68 the      *)
(* ESC instances at every even R >= 1278 now rest on            *)
(* TAIL2_END23 alone.                                           *)
(* ============================================================ *)

Lemma ESC_ITER_BIG8_68 : TAIL2_END23 ->
  forall M beta, 616 <= M -> 4 <= beta ->
  exists P' t c, run t (entry_sec (false :: repeat true (2 * M + 52)) beta) = Some c
    /\ cfg_sim c (entry_sec P' (2 * beta + 4))
    /\ 1 <= t.
Proof.
  intros Hend M beta HM Hb.
  destruct (PASS (false :: repeat true (2 * M + 52)) (beta - 2) ltac:(lia))
    as [c1 [Hr1 Hs1]].
  rewrite (esc_bridge (2 * M + 52) (beta - 2)) in Hs1.
  destruct (ESC_ERA_LAW_68 Hend M beta HM ltac:(lia))
    as [n2 [c2 [pb [a [Hr2 [Hs2 Ha]]]]]].
  destruct (run_trans_sim _ _ _ _ _ _ Hr1 Hs1 Hr2) as [c2' [Hr HsT]].
  assert (Hs : cfg_sim c2' (rcsec (false :: repeat true (S a) ++ enc pb)
                                  (2 * beta + 2) [(1, 2)]))
    by (eapply cfg_sim_trans; eassumption).
  assert (Hfin : rcsec (false :: repeat true (S a) ++ enc pb)
                       (2 * beta + 2) [(1, 2)]
                 = entry_sec (false :: repeat true (S a) ++ enc pb)
                             (2 * beta + 4)).
  { unfold entry_sec.
    replace (2 * beta + 4 - 2) with (2 * beta + 2) by lia.
    reflexivity. }
  rewrite Hfin in Hs.
  exists (false :: repeat true (S a) ++ enc pb).
  eexists. exists c2'. split; [exact Hr |]. split; [exact Hs | lia].
Qed.
Lemma ESC_ITER_BIG8_68_step : TAIL2_END23 ->
  forall M beta, 616 <= M -> 4 <= beta ->
  loop_step (false :: repeat true (2 * M + 52)) beta.
Proof.
  intros Hend M beta HM Hb.
  destruct (ESC_ITER_BIG8_68 Hend M beta HM Hb) as [P' [t [c [Hr [Hs Ht]]]]].
  unfold loop_step.
  exists P', (2 * beta + 4), t, c.
  split; [exact Ht |]. split; [exact Hr |]. split; [exact Hs | lia].
Qed.

(* ============================================================ *)
(* Part 4ad (Phase 69): the same discharge modulo the strictly  *)
(* smaller core TAIL2_END24 (Grind37p.v).  Phase 69             *)
(* characterised the twenty-third re-descent of the TOP22       *)
(* state (rocq/hsim69.py): TOP22's front + GRIND23 + DIPGRIND   *)
(* (52629703874, 2(j - 52629703877)) lands on the DIP23 spine,   *)
(* from which a FIXED 5253-step parse CASCADE69 (arbitrary      *)
(* tail) regrows the stack onto the TOP23 state                 *)
(* HB [20232815075; 10247151613; 2999815991; 1774085758; 269867176; 50857619; 31286212; 4825395; 735859; 399391; 20959; 10624; 211; 111; 35; 20; 0] 54204527085 1 105259407755 *)
(* ((r23, 2) :: (1, 1) :: (1, 2)^(beta - 1)),                   *)
(* r23 = 2(j - 52629703877).  The TOP23 frame STANDS at 17      *)
(* blocks against TOP22 (17 blocks).  TOP23 closes for          *)
(* r23 = 2, 4, 6 outright and for 8 <= r23 <= 210518815514      *)
(* by CLEANG_even at counter 52629703874, so TAIL2_END23 is     *)
(* proved for 52629703878 <= j <= 157889111634 (TOP22            *)
(* parameters).  For r23 >= 210518815516 the GRIND24 pair       *)
(* takes the DIPDESC boundary a twenty-fourth time and the walk *)
(* descends through a TWENTY-FOURTH cascade (new constants      *)
(* again, not a periodic cycle); the residual is TAIL2_END24:   *)
(* the TOP23 totality at r23 = 2j, j >= 105259407758 (TOP23      *)
(* parameters).  Via TAIL2_END23_of69 + ESC_ERA_LAW_69 the      *)
(* ESC instances at every even R >= 1278 now rest on            *)
(* TAIL2_END24 alone.                                           *)
(* ============================================================ *)

Lemma ESC_ITER_BIG8_69 : TAIL2_END24 ->
  forall M beta, 616 <= M -> 4 <= beta ->
  exists P' t c, run t (entry_sec (false :: repeat true (2 * M + 52)) beta) = Some c
    /\ cfg_sim c (entry_sec P' (2 * beta + 4))
    /\ 1 <= t.
Proof.
  intros Hend M beta HM Hb.
  destruct (PASS (false :: repeat true (2 * M + 52)) (beta - 2) ltac:(lia))
    as [c1 [Hr1 Hs1]].
  rewrite (esc_bridge (2 * M + 52) (beta - 2)) in Hs1.
  destruct (ESC_ERA_LAW_69 Hend M beta HM ltac:(lia))
    as [n2 [c2 [pb [a [Hr2 [Hs2 Ha]]]]]].
  destruct (run_trans_sim _ _ _ _ _ _ Hr1 Hs1 Hr2) as [c2' [Hr HsT]].
  assert (Hs : cfg_sim c2' (rcsec (false :: repeat true (S a) ++ enc pb)
                                  (2 * beta + 2) [(1, 2)]))
    by (eapply cfg_sim_trans; eassumption).
  assert (Hfin : rcsec (false :: repeat true (S a) ++ enc pb)
                       (2 * beta + 2) [(1, 2)]
                 = entry_sec (false :: repeat true (S a) ++ enc pb)
                             (2 * beta + 4)).
  { unfold entry_sec.
    replace (2 * beta + 4 - 2) with (2 * beta + 2) by lia.
    reflexivity. }
  rewrite Hfin in Hs.
  exists (false :: repeat true (S a) ++ enc pb).
  eexists. exists c2'. split; [exact Hr |]. split; [exact Hs | lia].
Qed.
Lemma ESC_ITER_BIG8_69_step : TAIL2_END24 ->
  forall M beta, 616 <= M -> 4 <= beta ->
  loop_step (false :: repeat true (2 * M + 52)) beta.
Proof.
  intros Hend M beta HM Hb.
  destruct (ESC_ITER_BIG8_69 Hend M beta HM Hb) as [P' [t [c [Hr [Hs Ht]]]]].
  unfold loop_step.
  exists P', (2 * beta + 4), t, c.
  split; [exact Ht |]. split; [exact Hr |]. split; [exact Hs | lia].
Qed.

(* ============================================================ *)
(* Part 4ae (Phase 70): the same discharge modulo the strictly  *)
(* smaller core TAIL2_END25 (Grind38p.v).  Phase 70             *)
(* characterised the twenty-fourth re-descent of the TOP23      *)
(* state (rocq/hsim70.py): TOP23's front + GRIND24 + DIPGRIND   *)
(* (105259407754, 2(j - 105259407757)) lands on the DIP24        *)
(* spine, from which a FIXED 3236-step parse CASCADE70          *)
(* (arbitrary tail) regrows the stack onto the TOP24 state      *)
(* HB [26232447061; 3052983444; 1181183951; 735811771; 83962875; 42618613; 20005395; 11093051; 2675963; 1361450; 131450; 43587; 24413; 5311; 2881; 1065; 556; 50; 14; 5] 149972557538 1 224257712447 *)
(* ((r24, 2) :: (1, 1) :: (1, 2)^(beta - 1)),                   *)
(* r24 = 2(j - 105259407757).  The TOP24 frame GREW by four     *)
(* blocks against TOP23 (21 blocks against 17).  TOP24 closes   *)
(* for r24 = 2, 4, 6 outright and for 8 <= r24 <= 448515424898  *)
(* by CLEANG_even at counter 105259407754, so TAIL2_END24 is    *)
(* proved for 105259407758 <= j <= 329517120206 (TOP23           *)
(* parameters).  For r24 >= 448515424900 the GRIND25 pair       *)
(* takes the DIPDESC boundary a twenty-fifth time and the walk  *)
(* descends through a TWENTY-FIFTH cascade (new constants       *)
(* again, not a periodic cycle); the residual is TAIL2_END25:   *)
(* the TOP24 totality at r24 = 2j, j >= 224257712450 (TOP24      *)
(* parameters).  Via TAIL2_END24_of70 + ESC_ERA_LAW_70 the      *)
(* ESC instances at every even R >= 1278 now rest on            *)
(* TAIL2_END25 alone.                                           *)
(* ============================================================ *)

Lemma ESC_ITER_BIG8_70 : TAIL2_END25 ->
  forall M beta, 616 <= M -> 4 <= beta ->
  exists P' t c, run t (entry_sec (false :: repeat true (2 * M + 52)) beta) = Some c
    /\ cfg_sim c (entry_sec P' (2 * beta + 4))
    /\ 1 <= t.
Proof.
  intros Hend M beta HM Hb.
  destruct (PASS (false :: repeat true (2 * M + 52)) (beta - 2) ltac:(lia))
    as [c1 [Hr1 Hs1]].
  rewrite (esc_bridge (2 * M + 52) (beta - 2)) in Hs1.
  destruct (ESC_ERA_LAW_70 Hend M beta HM ltac:(lia))
    as [n2 [c2 [pb [a [Hr2 [Hs2 Ha]]]]]].
  destruct (run_trans_sim _ _ _ _ _ _ Hr1 Hs1 Hr2) as [c2' [Hr HsT]].
  assert (Hs : cfg_sim c2' (rcsec (false :: repeat true (S a) ++ enc pb)
                                  (2 * beta + 2) [(1, 2)]))
    by (eapply cfg_sim_trans; eassumption).
  assert (Hfin : rcsec (false :: repeat true (S a) ++ enc pb)
                       (2 * beta + 2) [(1, 2)]
                 = entry_sec (false :: repeat true (S a) ++ enc pb)
                             (2 * beta + 4)).
  { unfold entry_sec.
    replace (2 * beta + 4 - 2) with (2 * beta + 2) by lia.
    reflexivity. }
  rewrite Hfin in Hs.
  exists (false :: repeat true (S a) ++ enc pb).
  eexists. exists c2'. split; [exact Hr |]. split; [exact Hs | lia].
Qed.
Lemma ESC_ITER_BIG8_70_step : TAIL2_END25 ->
  forall M beta, 616 <= M -> 4 <= beta ->
  loop_step (false :: repeat true (2 * M + 52)) beta.
Proof.
  intros Hend M beta HM Hb.
  destruct (ESC_ITER_BIG8_70 Hend M beta HM Hb) as [P' [t [c [Hr [Hs Ht]]]]].
  unfold loop_step.
  exists P', (2 * beta + 4), t, c.
  split; [exact Ht |]. split; [exact Hr |]. split; [exact Hs | lia].
Qed.

(* ============================================================ *)
(* Part 4af (Phase 71): the same discharge modulo the strictly  *)
(* smaller core TAIL2_END26 (Grind39p.v).  Phase 71             *)
(* characterised the twenty-fifth re-descent of the TOP24       *)
(* state (rocq/hsim71.py): TOP24's front + GRIND25 + DIPGRIND   *)
(* (224257712446, 2(j - 224257712449)) lands on the DIP25        *)
(* spine, from which a FIXED 773-step parse CASCADE71           *)
(* (arbitrary tail) regrows the stack onto the TOP25 state      *)
(* HB [52464894125; 26923062600; 2589186773; 1601251241; 221248228; 27158224; 1360629; 831320; 150379; 91276; 10676; 1391; 225; 48; 5] 321765375861 1 448515424899 *)
(* ((r25, 2) :: (1, 1) :: (1, 2)^(beta - 1)),                   *)
(* r25 = 2(j - 224257712449).  The TOP25 frame SHRANK by five   *)
(* blocks against TOP24 (16 blocks against 21).  TOP25 closes   *)
(* for r25 = 2, 4, 6 outright and for 8 <= r25 <= 897030849802  *)
(* by CLEANG_even at counter 224257712446, so TAIL2_END25 is    *)
(* proved for 224257712450 <= j <= 672773137350 (TOP24           *)
(* parameters).  For r25 >= 897030849804 the GRIND26 pair       *)
(* takes the DIPDESC boundary a twenty-sixth time and the walk  *)
(* descends through a TWENTY-SIXTH cascade (new constants       *)
(* again, not a periodic cycle); the residual is TAIL2_END26:   *)
(* the TOP25 totality at r25 = 2j, j >= 448515424902 (TOP25      *)
(* parameters).  Via TAIL2_END25_of71 + ESC_ERA_LAW_71 the      *)
(* ESC instances at every even R >= 1278 now rest on            *)
(* TAIL2_END26 alone.                                           *)
(* ============================================================ *)

Lemma ESC_ITER_BIG8_71 : TAIL2_END26 ->
  forall M beta, 616 <= M -> 4 <= beta ->
  exists P' t c, run t (entry_sec (false :: repeat true (2 * M + 52)) beta) = Some c
    /\ cfg_sim c (entry_sec P' (2 * beta + 4))
    /\ 1 <= t.
Proof.
  intros Hend M beta HM Hb.
  destruct (PASS (false :: repeat true (2 * M + 52)) (beta - 2) ltac:(lia))
    as [c1 [Hr1 Hs1]].
  rewrite (esc_bridge (2 * M + 52) (beta - 2)) in Hs1.
  destruct (ESC_ERA_LAW_71 Hend M beta HM ltac:(lia))
    as [n2 [c2 [pb [a [Hr2 [Hs2 Ha]]]]]].
  destruct (run_trans_sim _ _ _ _ _ _ Hr1 Hs1 Hr2) as [c2' [Hr HsT]].
  assert (Hs : cfg_sim c2' (rcsec (false :: repeat true (S a) ++ enc pb)
                                  (2 * beta + 2) [(1, 2)]))
    by (eapply cfg_sim_trans; eassumption).
  assert (Hfin : rcsec (false :: repeat true (S a) ++ enc pb)
                       (2 * beta + 2) [(1, 2)]
                 = entry_sec (false :: repeat true (S a) ++ enc pb)
                             (2 * beta + 4)).
  { unfold entry_sec.
    replace (2 * beta + 4 - 2) with (2 * beta + 2) by lia.
    reflexivity. }
  rewrite Hfin in Hs.
  exists (false :: repeat true (S a) ++ enc pb).
  eexists. exists c2'. split; [exact Hr |]. split; [exact Hs | lia].
Qed.
Lemma ESC_ITER_BIG8_71_step : TAIL2_END26 ->
  forall M beta, 616 <= M -> 4 <= beta ->
  loop_step (false :: repeat true (2 * M + 52)) beta.
Proof.
  intros Hend M beta HM Hb.
  destruct (ESC_ITER_BIG8_71 Hend M beta HM Hb) as [P' [t [c [Hr [Hs Ht]]]]].
  unfold loop_step.
  exists P', (2 * beta + 4), t, c.
  split; [exact Ht |]. split; [exact Hr |]. split; [exact Hs | lia].
Qed.

(* ============================================================ *)
(* Part 4ag (Phase 72): the same discharge modulo the strictly  *)
(* smaller core TAIL2_END27 (Grind40p.v).  Phase 72             *)
(* characterised the twenty-sixth re-descent of the TOP25       *)
(* state (rocq/hsim72.py): TOP25's front + GRIND26 + DIPGRIND   *)
(* (448515424898, 2(j - 448515424901)) lands on the DIP26        *)
(* spine, from which a FIXED 9933-step parse CASCADE72          *)
(* (arbitrary tail) regrows the stack onto the TOP26 state      *)
(* HB [145941053091; 22294047517; 11347936802; 5868482479; 3006963066; 245140838; 31687688; 13880557; 8471662; 1060669; 174239; 104511; 17481; 12514; 2964; 523; 265; 14; 5] 658375001412 1 904006860901 *)
(* ((r26, 2) :: (1, 1) :: (1, 2)^(beta - 1)),                   *)
(* r26 = 2(j - 448515424901).  The TOP26 frame GREW by four     *)
(* blocks against TOP25 (20 blocks against 16).  TOP26 closes   *)
(* for r26 = 2, 4, 6 outright and for 8 <= r26 <= 1808013721806 *)
(* by CLEANG_even at counter 904006860900, so TAIL2_END26 is    *)
(* proved for 448515424902 <= j <= 1352522285804 (TOP25          *)
(* parameters).  For r26 >= 1808013721808 the GRIND27 pair      *)
(* takes the DIPDESC boundary a twenty-seventh time and the     *)
(* walk descends through a TWENTY-SEVENTH cascade (new          *)
(* constants again, not a periodic cycle); the residual is     *)
(* TAIL2_END27: the TOP26 totality at r26 = 2j,                 *)
(* j >= 904006860904 (TOP26 parameters).  Via                   *)
(* TAIL2_END26_of72 + ESC_ERA_LAW_72 the ESC instances at       *)
(* every even R >= 1278 now rest on TAIL2_END27 alone.          *)
(* ============================================================ *)

Lemma ESC_ITER_BIG8_72 : TAIL2_END27 ->
  forall M beta, 616 <= M -> 4 <= beta ->
  exists P' t c, run t (entry_sec (false :: repeat true (2 * M + 52)) beta) = Some c
    /\ cfg_sim c (entry_sec P' (2 * beta + 4))
    /\ 1 <= t.
Proof.
  intros Hend M beta HM Hb.
  destruct (PASS (false :: repeat true (2 * M + 52)) (beta - 2) ltac:(lia))
    as [c1 [Hr1 Hs1]].
  rewrite (esc_bridge (2 * M + 52) (beta - 2)) in Hs1.
  destruct (ESC_ERA_LAW_72 Hend M beta HM ltac:(lia))
    as [n2 [c2 [pb [a [Hr2 [Hs2 Ha]]]]]].
  destruct (run_trans_sim _ _ _ _ _ _ Hr1 Hs1 Hr2) as [c2' [Hr HsT]].
  assert (Hs : cfg_sim c2' (rcsec (false :: repeat true (S a) ++ enc pb)
                                  (2 * beta + 2) [(1, 2)]))
    by (eapply cfg_sim_trans; eassumption).
  assert (Hfin : rcsec (false :: repeat true (S a) ++ enc pb)
                       (2 * beta + 2) [(1, 2)]
                 = entry_sec (false :: repeat true (S a) ++ enc pb)
                             (2 * beta + 4)).
  { unfold entry_sec.
    replace (2 * beta + 4 - 2) with (2 * beta + 2) by lia.
    reflexivity. }
  rewrite Hfin in Hs.
  exists (false :: repeat true (S a) ++ enc pb).
  eexists. exists c2'. split; [exact Hr |]. split; [exact Hs | lia].
Qed.
Lemma ESC_ITER_BIG8_72_step : TAIL2_END27 ->
  forall M beta, 616 <= M -> 4 <= beta ->
  loop_step (false :: repeat true (2 * M + 52)) beta.
Proof.
  intros Hend M beta HM Hb.
  destruct (ESC_ITER_BIG8_72 Hend M beta HM Hb) as [P' [t [c [Hr [Hs Ht]]]]].
  unfold loop_step.
  exists P', (2 * beta + 4), t, c.
  split; [exact Ht |]. split; [exact Hr |]. split; [exact Hs | lia].
Qed.

(* ============================================================ *)
(* Part 4ah (Phase 73): the same discharge modulo the strictly  *)
(* smaller core TAIL2_END28 (Grind41p.v).  Phase 73             *)
(* characterised the twenty-seventh re-descent of the TOP26     *)
(* state (rocq/hsim73.py): TOP26's front + GRIND27 + DIPGRIND   *)
(* (904006860900, 2(j - 904006860903)) lands on the DIP27        *)
(* spine, from which a FIXED 17-step parse CASCADE73            *)
(* (arbitrary tail) regrows the stack onto the TOP27 state      *)
(* HB [314176153701; 157288989893; 5868482479; 3006963066; 245140838; 31687688; 13880557; 8471662; 1060669; 174239; 104511; 17481; 12514; 2964; 523; 265; 14; 5] 1270499756129 1 1808013721807 *)
(* ((r27, 2) :: (1, 1) :: (1, 2)^(beta - 1)),                   *)
(* r27 = 2(j - 904006860903).  The TOP27 frame SHRANK by one    *)
(* block against TOP26 (19 blocks against 20).  TOP27 closes    *)
(* for r27 = 2, 4, 6 outright and for 8 <= r27 <= 3616027443618 *)
(* by CLEANG_even at counter 1808013721806, so TAIL2_END27 is   *)
(* proved for 904006860904 <= j <= 2712020582712 (TOP26         *)
(* parameters).  For r27 >= 3616027443620 the GRIND28 pair      *)
(* takes the DIPDESC boundary a twenty-eighth time and the      *)
(* walk descends through a TWENTY-EIGHTH cascade (new           *)
(* constants again, not a periodic cycle); the residual is      *)
(* TAIL2_END28: the TOP27 totality at r27 = 2j,                 *)
(* j >= 1808013721810 (TOP27 parameters).  Via                  *)
(* TAIL2_END27_of73 + ESC_ERA_LAW_73 the ESC instances at       *)
(* every even R >= 1278 now rest on TAIL2_END28 alone.          *)
(* ============================================================ *)

Lemma ESC_ITER_BIG8_73 : TAIL2_END28 ->
  forall M beta, 616 <= M -> 4 <= beta ->
  exists P' t c, run t (entry_sec (false :: repeat true (2 * M + 52)) beta) = Some c
    /\ cfg_sim c (entry_sec P' (2 * beta + 4))
    /\ 1 <= t.
Proof.
  intros Hend M beta HM Hb.
  destruct (PASS (false :: repeat true (2 * M + 52)) (beta - 2) ltac:(lia))
    as [c1 [Hr1 Hs1]].
  rewrite (esc_bridge (2 * M + 52) (beta - 2)) in Hs1.
  destruct (ESC_ERA_LAW_73 Hend M beta HM ltac:(lia))
    as [n2 [c2 [pb [a [Hr2 [Hs2 Ha]]]]]].
  destruct (run_trans_sim _ _ _ _ _ _ Hr1 Hs1 Hr2) as [c2' [Hr HsT]].
  assert (Hs : cfg_sim c2' (rcsec (false :: repeat true (S a) ++ enc pb)
                                  (2 * beta + 2) [(1, 2)]))
    by (eapply cfg_sim_trans; eassumption).
  assert (Hfin : rcsec (false :: repeat true (S a) ++ enc pb)
                       (2 * beta + 2) [(1, 2)]
                 = entry_sec (false :: repeat true (S a) ++ enc pb)
                             (2 * beta + 4)).
  { unfold entry_sec.
    replace (2 * beta + 4 - 2) with (2 * beta + 2) by lia.
    reflexivity. }
  rewrite Hfin in Hs.
  exists (false :: repeat true (S a) ++ enc pb).
  eexists. exists c2'. split; [exact Hr |]. split; [exact Hs | lia].
Qed.
Lemma ESC_ITER_BIG8_73_step : TAIL2_END28 ->
  forall M beta, 616 <= M -> 4 <= beta ->
  loop_step (false :: repeat true (2 * M + 52)) beta.
Proof.
  intros Hend M beta HM Hb.
  destruct (ESC_ITER_BIG8_73 Hend M beta HM Hb) as [P' [t [c [Hr [Hs Ht]]]]].
  unfold loop_step.
  exists P', (2 * beta + 4), t, c.
  split; [exact Ht |]. split; [exact Hr |]. split; [exact Hs | lia].
Qed.

(* ----------------------------------------------------------------- *)
(* ============================================================ *)
(* Part 4ai (Phase 74): the same discharge modulo the strictly  *)
(* smaller core TAIL2_END29 (Grind42p.v).  Phase 74             *)
(* characterised the twenty-eighth re-descent of the TOP27      *)
(* state (rocq/hsim74.py): TOP27's front + GRIND28 + DIPGRIND   *)
(* (1808013721806, 2(j - 1808013721809)) lands on the DIP28      *)
(* spine, from which a FIXED 7068-step parse CASCADE74          *)
(* (arbitrary tail) regrows the stack onto the TOP28 state      *)
(* HB [365382682191; 33216218060; 5775072811; 970205085; 143429394; 17561407; 3241267; 1809749; 382963; 217353; 55727; 29546; 2788; 481; 91; 57; 5] 2511496264362 1 4258174892343 *)
(* ((r28, 2) :: (1, 1) :: (1, 2)^(beta - 1)),                   *)
(* r28 = 2(j - 1808013721809).  The TOP28 frame SHRANK by one   *)
(* block against TOP27 (18 blocks against 19).  TOP28 closes    *)
(* for r28 = 2, 4, 6 outright and for 8 <= r28 <= 8516349784690 *)
(* by CLEANG_even at counter 1808013721806, so TAIL2_END28 is   *)
(* proved for 1808013721810 <= j <= 6066188614154 (TOP27        *)
(* parameters).  For r28 >= 8516349784692 the GRIND29 pair      *)
(* takes the DIPDESC boundary a twenty-ninth time and the       *)
(* walk descends through a TWENTY-NINTH cascade (new            *)
(* constants again, not a periodic cycle); the residual is      *)
(* TAIL2_END29: the TOP28 totality at r28 = 2j,                 *)
(* j >= 4258174892346 (TOP28 parameters).  Via                  *)
(* TAIL2_END28_of74 + ESC_ERA_LAW_74 the ESC instances at       *)
(* every even R >= 1278 now rest on TAIL2_END29 alone.          *)
(* ============================================================ *)

Lemma ESC_ITER_BIG8_74 : TAIL2_END29 ->
  forall M beta, 616 <= M -> 4 <= beta ->
  exists P' t c, run t (entry_sec (false :: repeat true (2 * M + 52)) beta) = Some c
    /\ cfg_sim c (entry_sec P' (2 * beta + 4))
    /\ 1 <= t.
Proof.
  intros Hend M beta HM Hb.
  destruct (PASS (false :: repeat true (2 * M + 52)) (beta - 2) ltac:(lia))
    as [c1 [Hr1 Hs1]].
  rewrite (esc_bridge (2 * M + 52) (beta - 2)) in Hs1.
  destruct (ESC_ERA_LAW_74 Hend M beta HM ltac:(lia))
    as [n2 [c2 [pb [a [Hr2 [Hs2 Ha]]]]]].
  destruct (run_trans_sim _ _ _ _ _ _ Hr1 Hs1 Hr2) as [c2' [Hr HsT]].
  assert (Hs : cfg_sim c2' (rcsec (false :: repeat true (S a) ++ enc pb)
                                  (2 * beta + 2) [(1, 2)]))
    by (eapply cfg_sim_trans; eassumption).
  assert (Hfin : rcsec (false :: repeat true (S a) ++ enc pb)
                       (2 * beta + 2) [(1, 2)]
                 = entry_sec (false :: repeat true (S a) ++ enc pb)
                             (2 * beta + 4)).
  { unfold entry_sec.
    replace (2 * beta + 4 - 2) with (2 * beta + 2) by lia.
    reflexivity. }
  rewrite Hfin in Hs.
  exists (false :: repeat true (S a) ++ enc pb).
  eexists. exists c2'. split; [exact Hr |]. split; [exact Hs | lia].
Qed.
Lemma ESC_ITER_BIG8_74_step : TAIL2_END29 ->
  forall M beta, 616 <= M -> 4 <= beta ->
  loop_step (false :: repeat true (2 * M + 52)) beta.
Proof.
  intros Hend M beta HM Hb.
  destruct (ESC_ITER_BIG8_74 Hend M beta HM Hb) as [P' [t [c [Hr [Hs Ht]]]]].
  unfold loop_step.
  exists P', (2 * beta + 4), t, c.
  split; [exact Ht |]. split; [exact Hr |]. split; [exact Hs | lia].
Qed.


(* ============================================================ *)
(* Part 4aj (Phase 75): the same discharge modulo the strictly  *)
(* smaller core TAIL2_END30 (Grind43p.v).  Phase 75             *)
(* characterised the twenty-ninth re-descent of the TOP28       *)
(* state (rocq/hsim75.py): TOP28's front + GRIND29 + DIPGRIND   *)
(* (4258174892342, 2(j - 4258174892345)) lands on the DIP29      *)
(* spine, from which a FIXED 18395-step parse CASCADE75         *)
(* (arbitrary tail) regrows the stack onto the TOP29 state      *)
(* HB [1461530728775; 937880765119; 107243133895; 59996244101; 17718333323; 10183002231; 1891086269; 1127289338; 156095516; 51104429; 26268618; 1775501; 665763; 420911; 48259; 26097; 10405; 5572; 633; 103; 64; 5] 4577375063547 1 8516349784691 *)
(* ((r29, 2) :: (1, 1) :: (1, 2)^(beta - 1)),                   *)
(* r29 = 2(j - 4258174892345).  The TOP29 frame GREW by five    *)
(* blocks against TOP28 (23 blocks against 18).  TOP29 closes   *)
(* for r29 = 2, 4, 6 outright and for 8 <= r29 <= 17032699569386 *)
(* by CLEANG_even at counter 4258174892342, so TAIL2_END29 is   *)
(* proved for 4258174892346 <= j <= 12774524677038 (TOP28        *)
(* parameters).  For r29 >= 17032699569388 the GRIND30 pair      *)
(* takes the DIPDESC boundary a thirtieth time and the          *)
(* walk descends through a THIRTIETH cascade (new               *)
(* constants again, not a periodic cycle); the residual is      *)
(* TAIL2_END30: the TOP29 totality at r29 = 2j,                 *)
(* j >= 8516349784694 (TOP29 parameters).  Via                  *)
(* TAIL2_END29_of75 + ESC_ERA_LAW_75 the ESC instances at       *)
(* every even R >= 1278 now rest on TAIL2_END30 alone.          *)
(* ============================================================ *)

Lemma ESC_ITER_BIG8_75 : TAIL2_END30 ->
  forall M beta, 616 <= M -> 4 <= beta ->
  exists P' t c, run t (entry_sec (false :: repeat true (2 * M + 52)) beta) = Some c
    /\ cfg_sim c (entry_sec P' (2 * beta + 4))
    /\ 1 <= t.
Proof.
  intros Hend M beta HM Hb.
  destruct (PASS (false :: repeat true (2 * M + 52)) (beta - 2) ltac:(lia))
    as [c1 [Hr1 Hs1]].
  rewrite (esc_bridge (2 * M + 52) (beta - 2)) in Hs1.
  destruct (ESC_ERA_LAW_75 Hend M beta HM ltac:(lia))
    as [n2 [c2 [pb [a [Hr2 [Hs2 Ha]]]]]].
  destruct (run_trans_sim _ _ _ _ _ _ Hr1 Hs1 Hr2) as [c2' [Hr HsT]].
  assert (Hs : cfg_sim c2' (rcsec (false :: repeat true (S a) ++ enc pb)
                                  (2 * beta + 2) [(1, 2)]))
    by (eapply cfg_sim_trans; eassumption).
  assert (Hfin : rcsec (false :: repeat true (S a) ++ enc pb)
                       (2 * beta + 2) [(1, 2)]
                 = entry_sec (false :: repeat true (S a) ++ enc pb)
                             (2 * beta + 4)).
  { unfold entry_sec.
    replace (2 * beta + 4 - 2) with (2 * beta + 2) by lia.
    reflexivity. }
  rewrite Hfin in Hs.
  exists (false :: repeat true (S a) ++ enc pb).
  eexists. exists c2'. split; [exact Hr |]. split; [exact Hs | lia].
Qed.
Lemma ESC_ITER_BIG8_75_step : TAIL2_END30 ->
  forall M beta, 616 <= M -> 4 <= beta ->
  loop_step (false :: repeat true (2 * M + 52)) beta.
Proof.
  intros Hend M beta HM Hb.
  destruct (ESC_ITER_BIG8_75 Hend M beta HM Hb) as [P' [t [c [Hr [Hs Ht]]]]].
  unfold loop_step.
  exists P', (2 * beta + 4), t, c.
  split; [exact Ht |]. split; [exact Hr |]. split; [exact Hs | lia].
Qed.


(* ============================================================ *)
(* Part 4ak (Phase 76): the same discharge modulo the strictly  *)
(* smaller core TAIL2_END31 (Grind44p.v).  Phase 76             *)
(* characterised the thirtieth re-descent of the TOP29          *)
(* state (rocq/hsim76.py): TOP29's front + GRIND30 + DIPGRIND   *)
(* (8516349784690, 2(j - 8516349784693)) lands on the DIP30      *)
(* spine, from which a FIXED 8231-step parse CASCADE76          *)
(* (arbitrary tail) regrows the stack onto the TOP30 state      *)
(* HB [1959700014303; 325047868718; 54625962029; 7334756709; 4984960966; 738785132; 53365157; 10530727; 5292201; 1451615; 783327; 268955; 145038; 12518; 1604; 185; 122; 20; 0] 11684714049078 1 18687013175381 *)
(* ((r30, 2) :: (1, 1) :: (1, 2)^(beta - 1)),                   *)
(* r30 = 2(j - 8516349784693).  The TOP30 frame SHRANK by three *)
(* blocks against TOP29 (20 blocks against 23).  TOP30 closes   *)
(* for r30 = 2, 4, 6 outright and for 8 <= r30 <= 37374026350766 *)
(* by CLEANG_even at counter 8516349784690, so TAIL2_END30 is   *)
(* proved for 8516349784694 <= j <= 27203362960076 (TOP29        *)
(* parameters).  For r30 >= 37374026350768 the GRIND31 pair      *)
(* takes the DIPDESC boundary a thirty-first time and the       *)
(* walk descends through a THIRTY-FIRST cascade (new            *)
(* constants again, not a periodic cycle); the residual is      *)
(* TAIL2_END31: the TOP30 totality at r30 = 2j,                 *)
(* j >= 18687013175384 (TOP30 parameters).  Via                 *)
(* TAIL2_END30_of76 + ESC_ERA_LAW_76 the ESC instances at       *)
(* every even R >= 1278 now rest on TAIL2_END31 alone.          *)
(* ============================================================ *)

Lemma ESC_ITER_BIG8_76 : TAIL2_END31 ->
  forall M beta, 616 <= M -> 4 <= beta ->
  exists P' t c, run t (entry_sec (false :: repeat true (2 * M + 52)) beta) = Some c
    /\ cfg_sim c (entry_sec P' (2 * beta + 4))
    /\ 1 <= t.
Proof.
  intros Hend M beta HM Hb.
  destruct (PASS (false :: repeat true (2 * M + 52)) (beta - 2) ltac:(lia))
    as [c1 [Hr1 Hs1]].
  rewrite (esc_bridge (2 * M + 52) (beta - 2)) in Hs1.
  destruct (ESC_ERA_LAW_76 Hend M beta HM ltac:(lia))
    as [n2 [c2 [pb [a [Hr2 [Hs2 Ha]]]]]].
  destruct (run_trans_sim _ _ _ _ _ _ Hr1 Hs1 Hr2) as [c2' [Hr HsT]].
  assert (Hs : cfg_sim c2' (rcsec (false :: repeat true (S a) ++ enc pb)
                                  (2 * beta + 2) [(1, 2)]))
    by (eapply cfg_sim_trans; eassumption).
  assert (Hfin : rcsec (false :: repeat true (S a) ++ enc pb)
                       (2 * beta + 2) [(1, 2)]
                 = entry_sec (false :: repeat true (S a) ++ enc pb)
                             (2 * beta + 4)).
  { unfold entry_sec.
    replace (2 * beta + 4 - 2) with (2 * beta + 2) by lia.
    reflexivity. }
  rewrite Hfin in Hs.
  exists (false :: repeat true (S a) ++ enc pb).
  eexists. exists c2'. split; [exact Hr |]. split; [exact Hs | lia].
Qed.
Lemma ESC_ITER_BIG8_76_step : TAIL2_END31 ->
  forall M beta, 616 <= M -> 4 <= beta ->
  loop_step (false :: repeat true (2 * M + 52)) beta.
Proof.
  intros Hend M beta HM Hb.
  destruct (ESC_ITER_BIG8_76 Hend M beta HM Hb) as [P' [t [c [Hr [Hs Ht]]]]].
  unfold loop_step.
  exists P', (2 * beta + 4), t, c.
  split; [exact Ht |]. split; [exact Hr |]. split; [exact Hs | lia].
Qed.


(* ============================================================ *)
(* Part 4al (Phase 77): the same discharge modulo the strictly  *)
(* smaller core TAIL2_END32 (Grind45p.v).  Phase 77             *)
(* characterised the thirty-first re-descent of the TOP30       *)
(* state (rocq/hsim77.py): TOP30's front + GRIND31 + DIPGRIND   *)
(* (18687013175380, 2(j - 18687013175383)) lands on the DIP31    *)
(* spine, from which a FIXED 30-step parse CASCADE77            *)
(* (arbitrary tail) regrows the stack onto the TOP31 state      *)
(* HB [3919400028609; 2175495958960; 116586680769; 59610922995; 738785132; 53365157; 10530727; 5292201; 1451615; 783327; 268955; 145038; 12518; 1604; 185; 122; 20; 0] 26452327195851 1 37374026350767 *)
(* ((r31, 2) :: (1, 1) :: (1, 2)^(beta - 1)),                   *)
(* r31 = 2(j - 18687013175383).  The TOP31 frame SHRANK by one  *)
(* block against TOP30 (19 blocks against 20).  TOP31 closes    *)
(* for r31 = 2, 4, 6 outright and for 8 <= r31 <= 74748052701538 *)
(* by CLEANG_even at counter 18687013175380, so TAIL2_END31 is  *)
(* proved for 18687013175384 <= j <= 56061039526152 (TOP30       *)
(* parameters).  For r31 >= 74748052701540 the GRIND32 pair      *)
(* takes the DIPDESC boundary a thirty-second time and the      *)
(* walk descends through a THIRTY-SECOND cascade (new           *)
(* constants again, not a periodic cycle); the residual is      *)
(* TAIL2_END32: the TOP31 totality at r31 = 2j,                 *)
(* j >= 37374026350770 (TOP31 parameters).  Via                 *)
(* TAIL2_END31_of77 + ESC_ERA_LAW_77 the ESC instances at       *)
(* every even R >= 1278 now rest on TAIL2_END32 alone.          *)
(* ============================================================ *)

Lemma ESC_ITER_BIG8_77 : TAIL2_END32 ->
  forall M beta, 616 <= M -> 4 <= beta ->
  exists P' t c, run t (entry_sec (false :: repeat true (2 * M + 52)) beta) = Some c
    /\ cfg_sim c (entry_sec P' (2 * beta + 4))
    /\ 1 <= t.
Proof.
  intros Hend M beta HM Hb.
  destruct (PASS (false :: repeat true (2 * M + 52)) (beta - 2) ltac:(lia))
    as [c1 [Hr1 Hs1]].
  rewrite (esc_bridge (2 * M + 52) (beta - 2)) in Hs1.
  destruct (ESC_ERA_LAW_77 Hend M beta HM ltac:(lia))
    as [n2 [c2 [pb [a [Hr2 [Hs2 Ha]]]]]].
  destruct (run_trans_sim _ _ _ _ _ _ Hr1 Hs1 Hr2) as [c2' [Hr HsT]].
  assert (Hs : cfg_sim c2' (rcsec (false :: repeat true (S a) ++ enc pb)
                                  (2 * beta + 2) [(1, 2)]))
    by (eapply cfg_sim_trans; eassumption).
  assert (Hfin : rcsec (false :: repeat true (S a) ++ enc pb)
                       (2 * beta + 2) [(1, 2)]
                 = entry_sec (false :: repeat true (S a) ++ enc pb)
                             (2 * beta + 4)).
  { unfold entry_sec.
    replace (2 * beta + 4 - 2) with (2 * beta + 2) by lia.
    reflexivity. }
  rewrite Hfin in Hs.
  exists (false :: repeat true (S a) ++ enc pb).
  eexists. exists c2'. split; [exact Hr |]. split; [exact Hs | lia].
Qed.
Lemma ESC_ITER_BIG8_77_step : TAIL2_END32 ->
  forall M beta, 616 <= M -> 4 <= beta ->
  loop_step (false :: repeat true (2 * M + 52)) beta.
Proof.
  intros Hend M beta HM Hb.
  destruct (ESC_ITER_BIG8_77 Hend M beta HM Hb) as [P' [t [c [Hr [Hs Ht]]]]].
  unfold loop_step.
  exists P', (2 * beta + 4), t, c.
  split; [exact Ht |]. split; [exact Hr |]. split; [exact Hs | lia].
Qed.


(* ============================================================ *)
(* Part 4am (Phase 78): the same discharge modulo the strictly  *)
(* smaller core TAIL2_END33 (Grind46p.v).  Phase 78             *)
(* characterised the thirty-second re-descent of the TOP31      *)
(* state (rocq/hsim78.py): TOP31's front + GRIND32 + DIPGRIND   *)
(* (37374026350766, 2(j - 37374026350769)) lands on the DIP32    *)
(* spine, from which a FIXED 33753-step parse CASCADE78         *)
(* (arbitrary tail) regrows the stack onto the TOP32 state      *)
(* HB [10106216237377; 2233776158023; 1436775402621; 241220104986; 57312779671; 31696360192; 3093764430; 428538070; 103525467; 55903909; 14145339; 8464461; 1652227; 1008179; 138633; 87682; 15090; 2233; 1376; 163; 73; 48; 5] 53051626465216 1 77683979725723 *)
(* ((r32, 2) :: (1, 1) :: (1, 2)^(beta - 1)),                   *)
(* r32 = 2(j - 37374026350769).  The TOP32 frame GREW by five   *)
(* blocks against TOP31 (24 blocks against 19).  TOP32 closes   *)
(* for r32 = 2, 4, 6 outright and for 8 <= r32 <= 155367959451450 *)
(* by CLEANG_even at counter 37374026350766, so TAIL2_END32 is  *)
(* proved for 37374026350770 <= j <= 114957906076494 (TOP31      *)
(* parameters).  For r32 >= 155367959451452 the GRIND33 pair     *)
(* takes the DIPDESC boundary a thirty-third time and the       *)
(* walk descends through a THIRTY-THIRD cascade (new            *)
(* constants again, not a periodic cycle); the residual is      *)
(* TAIL2_END33: the TOP32 totality at r32 = 2j,                 *)
(* j >= 77683979725726 (TOP32 parameters).  Via                 *)
(* TAIL2_END32_of78 + ESC_ERA_LAW_78 the ESC instances at       *)
(* every even R >= 1278 now rest on TAIL2_END33 alone.          *)
(* ============================================================ *)

Lemma ESC_ITER_BIG8_78 : TAIL2_END33 ->
  forall M beta, 616 <= M -> 4 <= beta ->
  exists P' t c, run t (entry_sec (false :: repeat true (2 * M + 52)) beta) = Some c
    /\ cfg_sim c (entry_sec P' (2 * beta + 4))
    /\ 1 <= t.
Proof.
  intros Hend M beta HM Hb.
  destruct (PASS (false :: repeat true (2 * M + 52)) (beta - 2) ltac:(lia))
    as [c1 [Hr1 Hs1]].
  rewrite (esc_bridge (2 * M + 52) (beta - 2)) in Hs1.
  destruct (ESC_ERA_LAW_78 Hend M beta HM ltac:(lia))
    as [n2 [c2 [pb [a [Hr2 [Hs2 Ha]]]]]].
  destruct (run_trans_sim _ _ _ _ _ _ Hr1 Hs1 Hr2) as [c2' [Hr HsT]].
  assert (Hs : cfg_sim c2' (rcsec (false :: repeat true (S a) ++ enc pb)
                                  (2 * beta + 2) [(1, 2)]))
    by (eapply cfg_sim_trans; eassumption).
  assert (Hfin : rcsec (false :: repeat true (S a) ++ enc pb)
                       (2 * beta + 2) [(1, 2)]
                 = entry_sec (false :: repeat true (S a) ++ enc pb)
                             (2 * beta + 4)).
  { unfold entry_sec.
    replace (2 * beta + 4 - 2) with (2 * beta + 2) by lia.
    reflexivity. }
  rewrite Hfin in Hs.
  exists (false :: repeat true (S a) ++ enc pb).
  eexists. exists c2'. split; [exact Hr |]. split; [exact Hs | lia].
Qed.
Lemma ESC_ITER_BIG8_78_step : TAIL2_END33 ->
  forall M beta, 616 <= M -> 4 <= beta ->
  loop_step (false :: repeat true (2 * M + 52)) beta.
Proof.
  intros Hend M beta HM Hb.
  destruct (ESC_ITER_BIG8_78 Hend M beta HM Hb) as [P' [t [c [Hr [Hs Ht]]]]].
  unfold loop_step.
  exists P', (2 * beta + 4), t, c.
  split; [exact Ht |]. split; [exact Hr |]. split; [exact Hs | lia].
Qed.


(* ============================================================ *)
(* Part 4an (Phase 79): the same discharge modulo the strictly  *)
(* smaller core TAIL2_END34 (Grind47p.v).  Phase 79             *)
(* characterised the thirty-third re-descent of the TOP32       *)
(* state (rocq/hsim79.py): TOP32's front + GRIND33 + DIPGRIND   *)
(* (77683979725722, 2(j - 77683979725725)) lands on the DIP33    *)
(* spine, from which a FIXED 17-step parse CASCADE79            *)
(* (arbitrary tail) regrows the stack onto the TOP33 state      *)
(* HB [22446208632779; 11542991639998; 241220104986; 57312779671; 31696360192; 3093764430; 428538070; 103525467; 55903909; 14145339; 8464461; 1652227; 1008179; 138633; 87682; 15090; 2233; 1376; 163; 73; 48; 5] 110523173716183 1 155367959451451 *)
(* ((r33, 2) :: (1, 1) :: (1, 2)^(beta - 1)),                   *)
(* r33 = 2(j - 77683979725725).  The TOP33 frame SHRANK by one  *)
(* block against TOP32 (23 blocks against 24).  TOP33 closes    *)
(* for r33 = 2, 4, 6 outright and for 8 <= r33 <= 310735918902902 *)
(* by CLEANG_even at counter 77683979725722, so TAIL2_END33 is  *)
(* proved for 77683979725726 <= j <= 233051939177178 (TOP32      *)
(* parameters).  For r33 >= 310735918902904 the GRIND34 pair     *)
(* takes the DIPDESC boundary a thirty-fourth time and the      *)
(* walk descends through a THIRTY-FOURTH cascade (new           *)
(* constants again, not a periodic cycle); the residual is      *)
(* TAIL2_END34: the TOP33 totality at r33 = 2j,                 *)
(* j >= 155367959451454 (TOP33 parameters).  Via                *)
(* TAIL2_END33_of79 + ESC_ERA_LAW_79 the ESC instances at       *)
(* every even R >= 1278 now rest on TAIL2_END34 alone.          *)
(* ============================================================ *)

Lemma ESC_ITER_BIG8_79 : TAIL2_END34 ->
  forall M beta, 616 <= M -> 4 <= beta ->
  exists P' t c, run t (entry_sec (false :: repeat true (2 * M + 52)) beta) = Some c
    /\ cfg_sim c (entry_sec P' (2 * beta + 4))
    /\ 1 <= t.
Proof.
  intros Hend M beta HM Hb.
  destruct (PASS (false :: repeat true (2 * M + 52)) (beta - 2) ltac:(lia))
    as [c1 [Hr1 Hs1]].
  rewrite (esc_bridge (2 * M + 52) (beta - 2)) in Hs1.
  destruct (ESC_ERA_LAW_79 Hend M beta HM ltac:(lia))
    as [n2 [c2 [pb [a [Hr2 [Hs2 Ha]]]]]].
  destruct (run_trans_sim _ _ _ _ _ _ Hr1 Hs1 Hr2) as [c2' [Hr HsT]].
  assert (Hs : cfg_sim c2' (rcsec (false :: repeat true (S a) ++ enc pb)
                                  (2 * beta + 2) [(1, 2)]))
    by (eapply cfg_sim_trans; eassumption).
  assert (Hfin : rcsec (false :: repeat true (S a) ++ enc pb)
                       (2 * beta + 2) [(1, 2)]
                 = entry_sec (false :: repeat true (S a) ++ enc pb)
                             (2 * beta + 4)).
  { unfold entry_sec.
    replace (2 * beta + 4 - 2) with (2 * beta + 2) by lia.
    reflexivity. }
  rewrite Hfin in Hs.
  exists (false :: repeat true (S a) ++ enc pb).
  eexists. exists c2'. split; [exact Hr |]. split; [exact Hs | lia].
Qed.
Lemma ESC_ITER_BIG8_79_step : TAIL2_END34 ->
  forall M beta, 616 <= M -> 4 <= beta ->
  loop_step (false :: repeat true (2 * M + 52)) beta.
Proof.
  intros Hend M beta HM Hb.
  destruct (ESC_ITER_BIG8_79 Hend M beta HM Hb) as [P' [t [c [Hr [Hs Ht]]]]].
  unfold loop_step.
  exists P', (2 * beta + 4), t, c.
  split; [exact Ht |]. split; [exact Hr |]. split; [exact Hs | lia].
Qed.

(* Part 5: the first two iterations, fully proved.                   *)
(* ----------------------------------------------------------------- *)

(* From the entry landing entry_tgt 30 n with n = 2j + 3, j <= 12:   *)
(* iteration 1 is SETTLED_ITER (beta = n + 2  |->  2n + 38, prefix   *)
(* the single block 0 1^(n+19)); iteration 2 is ESC_ITER at          *)
(* R = n + 13 = 2j + 16 <= 40 (beta  |->  4n + 80).                   *)
Lemma TWO_ITERS : forall n j, n = 2 * j + 3 -> j <= 12 ->
  exists P' t c, run t (entry_tgt 30 n) = Some c
    /\ cfg_sim c (entry_sec P' (4 * n + 80))
    /\ 1 <= t.
Proof.
  intros n j Hn Hj.
  assert (Hn2 : 2 <= n) by lia.
  destruct (SETTLED_ITER n Hn2) as [t1 [c1 [Hr1 [Hs1 Ht1]]]].
  assert (Hsim0 : cfg_sim (entry_tgt 30 n) (entry_sec (entryP 31) (n + 2))).
  { unfold entry_sec. replace (n + 2 - 2) with n by lia.
    exact (sim_entry 30 n). }
  destruct (run_sim_transfer _ _ _ _ Hsim0 Hr1) as [c1' [Hr1' Hs1']].
  assert (Hs1'' : cfg_sim c1'
    (entry_sec (false :: repeat true (n + 19)) (2 * n + 38)))
    by (eapply cfg_sim_trans; eassumption).
  assert (HR : (n + 13 = 2 \/ n + 13 = 4 \/ n + 13 = 6 \/ n + 13 = 8
    \/ n + 13 = 10 \/ n + 13 = 12 \/ n + 13 = 14
    \/ (exists m, n + 13 = 2 * m + 16 /\ m <= 12))).
  { do 7 right. exists j. split; lia. }
  destruct (ESC_ITER (n + 13) (2 * n + 38) HR ltac:(lia))
    as [P' [t2 [c2 [Hr2 [Hs2 Ht2]]]]].
  replace (n + 13 + 6) with (n + 19) in Hr2 by lia.
  destruct (run_trans_sim _ _ _ _ _ _ Hr1' Hs1'' Hr2) as [c2' [Hr HsT]].
  assert (Hs : cfg_sim c2' (entry_sec P' (2 * (2 * n + 38) + 4)))
    by (eapply cfg_sim_trans; eassumption).
  replace (2 * (2 * n + 38) + 4) with (4 * n + 80) in Hs by lia.
  exists P'. eexists. exists c2'. split; [exact Hr |].
  split; [exact Hs | lia].
Qed.

(* ----------------------------------------------------------------- *)
(* Part 6: the ascending loop and the headline assembly.             *)
(* ----------------------------------------------------------------- *)

(* Chains of loop iterations reach entry sections at strictly        *)
(* increasing times, with beta non-decreasing along the chain        *)
(* (in fact strictly increasing at every step).                      *)
Lemma loop_chain : forall (Hstep : forall P beta, 4 <= beta -> loop_step P beta),
  forall P beta, 4 <= beta -> forall k,
  exists Pk bk t c, run t (entry_sec P beta) = Some c
    /\ cfg_sim c (entry_sec Pk bk) /\ beta <= bk /\ k <= t.
Proof.
  intros Hstep P beta Hb k. induction k as [| k IH].
  - exists P, beta, 0, (entry_sec P beta).
    split; [reflexivity |].
    split; [apply cfg_sim_refl |]. split; lia.
  - destruct IH as [Pk [bk [t [c [Hr [Hs [Hb1 Hb2]]]]]]].
    destruct (Hstep Pk bk ltac:(lia))
      as [P' [b' [t' [c' [Ht' [Hr' [Hs' Hb']]]]]]].
    destruct (run_sim_transfer t' c (entry_sec Pk bk) c' Hs Hr')
      as [c'' [Hr'' Hs'']].
    exists P', b', (t + t'), c''.
    split.
    + rewrite run_split. rewrite Hr. exact Hr''.
    + split; [eapply cfg_sim_trans; eassumption |]. split; lia.
Qed.

(* The ascending-loop engine: if every entry section with            *)
(* beta >= 4 iterates, the run from any entry section never halts    *)
(* (run is defined at every length).                                 *)
Theorem LOOP_NONHALT : forall (Hstep : forall P beta, 4 <= beta -> loop_step P beta),
  forall P beta, 4 <= beta -> forall N, exists c, run N (entry_sec P beta) = Some c.
Proof.
  intros Hstep P beta Hb N.
  destruct (loop_chain Hstep P beta Hb N)
    as [Pk [bk [t [c [Hr [Hs [Hb1 Hb2]]]]]]].
  replace t with (N + (t - N)) in Hr by lia.
  rewrite run_split in Hr.
  destruct (run N (entry_sec P beta)) as [cN |] eqn:E;
    [exists cN; reflexivity | discriminate].
Qed.

(* The headline assembly, from the record configuration R.  The      *)
(* formation R -> first I-section (150 steps) is kernel-verified     *)
(* (Finite.R_reaches_Isec, used below); the two hypotheses are       *)
(* H_STD (the standard regime reaches an entry landing) and          *)
(* H_LOOP (loop_step at every entry section), as documented in the   *)
(* file header.                                                      *)
Theorem NONHALT_FROM_R :
  (exists t n B2 c, run t cfg_Isec = Some c
     /\ cfg_sim c (entry_tgt (B2 - 1) n) /\ 3 <= B2 /\ 2 <= n) ->
  (forall P beta, 4 <= beta -> loop_step P beta) ->
  forall N, exists c, run N cfg_R = Some c.
Proof.
  intros [t [n [B2 [c0 [Hr0 [Hs0 [HB2 Hn]]]]]]] Hstep.
  destruct R_reaches_Isec as [cR [HrR [HsRstate HsRtape]]].
  assert (HsR : cfg_sim cR cfg_Isec) by (unfold cfg_sim; split; assumption).
  destruct (run_sim_transfer t cR cfg_Isec c0 HsR Hr0)
    as [c0' [Hr0' Hs0']].
  assert (Hs1 : cfg_sim c0' (entry_tgt (B2 - 1) n))
    by (eapply cfg_sim_trans; eassumption).
  pose proof (sim_entry (B2 - 1) n) as Hse.
  replace (S (B2 - 1)) with B2 in Hse by lia.
  assert (Hs2 : cfg_sim c0' (entry_sec (entryP B2) (n + 2))).
  { eapply cfg_sim_trans; [exact Hs1 |].
    unfold entry_sec. replace (n + 2 - 2) with n by lia. exact Hse. }
  assert (Htot : forall N, exists c,
    run N (entry_sec (entryP B2) (n + 2)) = Some c).
  { apply (LOOP_NONHALT Hstep). lia. }
  assert (Hbig : run (150 + t) cfg_R = Some c0').
  { rewrite run_split. rewrite HrR. exact Hr0'. }
  exact (total_transfer cfg_R c0' (entry_sec (entryP B2) (n + 2))
           (150 + t) Hbig Hs2 Htot).
Qed.

(* ----------------------------------------------------------------- *)
(* Axiom audit: every headline result must be closed (the two        *)
(* hypotheses of NONHALT_FROM_R and ERA_GEN / Hstep are lemma        *)
(* parameters, not axioms).                                          *)
(* ----------------------------------------------------------------- *)

Print Assumptions PASS.
Print Assumptions esc_bridge.
Print Assumptions SETTLED_ITER.
Print Assumptions SETTLED_ITER_step.
Print Assumptions ERA_LAW_GEN.
Print Assumptions SETTLED_ITER_GEN.
Print Assumptions SETTLED_ITER_GEN_step.
Print Assumptions SETTLED_ITER_GEN_odd.
Print Assumptions SETTLED_ITER_GEN_odd_step.
Print Assumptions SETTLED_ITER_GEN_even.
Print Assumptions SETTLED_ITER_GEN_even_step.
Print Assumptions ESC_ITER.
Print Assumptions ESC_ITER_step.
Print Assumptions ESC_ITER_114.
Print Assumptions ESC_ITER_114_step.
Print Assumptions ESC_ITER_268.
Print Assumptions ESC_ITER_268_step.
Print Assumptions ESC_ITER_1276.
Print Assumptions ESC_ITER_1276_step.
Print Assumptions ESC_ITER_BIG8.
Print Assumptions ESC_ITER_BIG8_step.
Print Assumptions ESC_ITER_BIG8_43.
Print Assumptions ESC_ITER_BIG8_43_step.
Print Assumptions ESC_ITER_BIG8_44.
Print Assumptions ESC_ITER_BIG8_44_step.
Print Assumptions ESC_ITER_BIG8_45.
Print Assumptions ESC_ITER_BIG8_45_step.
Print Assumptions ESC_ITER_BIG8_46.
Print Assumptions ESC_ITER_BIG8_46_step.
Print Assumptions ESC_ITER_BIG8_47.
Print Assumptions ESC_ITER_BIG8_47_step.
Print Assumptions ESC_ITER_BIG8_48.
Print Assumptions ESC_ITER_BIG8_48_step.
Print Assumptions ESC_ITER_BIG8_49.
Print Assumptions ESC_ITER_BIG8_49_step.
Print Assumptions ESC_ITER_BIG8_50.
Print Assumptions ESC_ITER_BIG8_50_step.
Print Assumptions ESC_ITER_BIG8_51.
Print Assumptions ESC_ITER_BIG8_51_step.
Print Assumptions ESC_ITER_BIG8_52.
Print Assumptions ESC_ITER_BIG8_52_step.
Print Assumptions ESC_ITER_BIG8_53.
Print Assumptions ESC_ITER_BIG8_53_step.
Print Assumptions ESC_ITER_BIG8_54.
Print Assumptions ESC_ITER_BIG8_54_step.
Print Assumptions ESC_ITER_BIG8_55.
Print Assumptions ESC_ITER_BIG8_55_step.
Print Assumptions ESC_ITER_BIG8_56.
Print Assumptions ESC_ITER_BIG8_56_step.
Print Assumptions ESC_ITER_BIG8_57.
Print Assumptions ESC_ITER_BIG8_57_step.
Print Assumptions ESC_ITER_BIG8_58.
Print Assumptions ESC_ITER_BIG8_58_step.
Print Assumptions ESC_ITER_BIG8_59.
Print Assumptions ESC_ITER_BIG8_59_step.
Print Assumptions ESC_ITER_BIG8_60.
Print Assumptions ESC_ITER_BIG8_60_step.
Print Assumptions TWO_ITERS.
Print Assumptions loop_chain.
Print Assumptions LOOP_NONHALT.
Print Assumptions NONHALT_FROM_R.
