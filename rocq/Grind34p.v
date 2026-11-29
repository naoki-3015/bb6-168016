(* ================================================================= *)
(* Phase 66 (tail): the TOP20 closings, the residual core          *)
(* TAIL2_END21, TAIL2_END20_of66 and ESC_ERA_LAW_66.  Mirrors      *)
(* Grind33p.v at the TOP20 constants.                              *)
(* ================================================================= *)

Require Import List Bool Arith Lia ZArith.
Import ListNotations.
Require Import TM Sections Mirror TokenPass Recoord Era Esc Dev
               Grind Grind2 Grind3 Grind4 Grind5 Grind6 Grind7 Grind8
               Grind9 Grind10 Grind11 Grind12 Grind13 Grind14 Grind15
               Grind16 Grind17 Grind18 Grind19 Grind20 Grind21 Grind22
               Grind23 Grind24 Grind25 Grind26 Grind26a Grind26b
               Grind26c Grind26d Grind26e Grind26f Grind26g Grind27a
               Grind27b Grind27c Grind27d Grind27e Grind27f Grind27g
               Grind28p Grind28y Grind29a Grind29ab Grind29h Grind29l
               Grind29m Grind29n Grind29o Grind29p Grind32a Grind32ab
               Grind32h Grind32l Grind32m Grind32n Grind32o Grind32p
               Grind33a Grind33ab Grind33h Grind33l Grind33m Grind33n
               Grind33o Grind33p
               Grind34a Grind34ab Grind34h Grind34l Grind34m Grind34n
               Grind34o.
(* Section equality: componentwise, arithmetic leaves by lia.      *)
Ltac sec_eq :=
  repeat (first [ solve [reflexivity] | solve [lia] | f_equal ]).

(* Closed-numeral arithmetic: literals >= 7426 are parsed as       *)
(* Nat.of_num_uint atoms, which lia cannot relate to variables;    *)
(* for purely closed <= goals the boolean check decides them.      *)
Ltac closearith :=
  first [ lia
        | cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc];
          try (rewrite !Nat.tail_mul_spec); nia ].

Lemma TOP66_BAND : forall j beta, 4 <= j -> j <= (11761035287 + 2) -> 2 <= beta ->
  hsteps (HB [842830717; 63025383; 11807027; 7507436; 852443; 349099; 218947; 24705; 16550; 2582; 921; 608; 83; 33; 19; 0] 6562513644 1 11761035287
            ((2 * j, 2) :: (1, 1) :: repeat (1, 2) (beta - 1)) 1)
         (HB [11761035287; 6562513644; 842830717; 63025383; 11807027; 7507436; 852443; 349099; 218947; 24705; 16550; 2582; 921; 608; 83; 33; 19; 0]
            (2 * j + beta - 2) 1 (2 * beta + 1) [] 1).
Proof.
  intros j beta Hj1 Hj2 Hb.
  apply (hsteps_trans _ (HC [842830717; 63025383; 11807027; 7507436; 852443; 349099; 218947; 24705; 16550; 2582; 921; 608; 83; 33; 19; 0]
    6562513644 11761035286 2 ((2 * j - 2, 2) :: (1, 1)
            :: repeat (1, 2) (beta - 1)) 1)).
  { rewrite NUM66h.
    apply (sTUP [842830717; 63025383; 11807027; 7507436; 852443; 349099; 218947; 24705; 16550; 2582; 921; 608; 83; 33; 19; 0] 6562513644 11761035287
           (2 * j) 2 ((1, 1) :: repeat (1, 2) (beta - 1)) 1);
      [exact S66h0 | lia]. }
  apply (hsteps_trans _ (HB [842830717; 63025383; 11807027; 7507436; 852443; 349099; 218947; 24705; 16550; 2582; 921; 608; 83; 33; 19; 0]
    6562513643 1 11761035286 ((2, 2) :: (2 * j - 2, 2) :: (1, 1)
            :: repeat (1, 2) (beta - 1)) 1)).
  { rewrite NUM66a. rewrite NUM66b.
    apply (hGRIND_even 5880517641 [842830717; 63025383; 11807027; 7507436; 852443; 349099; 218947; 24705; 16550; 2582; 921; 608; 83; 33; 19; 0]
           6562513643 ((2 * j - 2, 2) :: (1, 1)
           :: repeat (1, 2) (beta - 1)) 1);
      [exact S66g1 | exact S66g2]. }
  apply (hsteps_trans _ (HC [6562513644; 842830717; 63025383; 11807027; 7507436; 852443; 349099; 218947; 24705; 16550; 2582; 921; 608; 83; 33; 19; 0] 11761035286 1 2 ((2 * j - 4, 2) :: (1, 1)
            :: repeat (1, 2) (beta - 1)) 1)).
  { rewrite NUM66i'. rewrite NUM66b.
    assert (E : ((2 * j - 2 - 2, 2) :: (1, 1)
              :: repeat (1, 2) (beta - 1))
              = ((2 * j - 4, 2) :: (1, 1) :: repeat (1, 2) (beta - 1)))
      by sec_eq.
    rewrite <- E.
    apply (sTUP2_1 [842830717; 63025383; 11807027; 7507436; 852443; 349099; 218947; 24705; 16550; 2582; 921; 608; 83; 33; 19; 0] 6562513643
           11761035285 (2 * j - 2) ((1, 1) :: repeat (1, 2) (beta - 1))
           1); lia. }
  apply (hsteps_trans _ (HB [6562513644; 842830717; 63025383; 11807027; 7507436; 852443; 349099; 218947; 24705; 16550; 2582; 921; 608; 83; 33; 19; 0] 11761035286 1 4 ((2 * j - 4, 2) :: (1, 1)
            :: repeat (1, 2) (beta - 1)) 1)).
  { apply (sTDN [6562513644; 842830717; 63025383; 11807027; 7507436; 852443; 349099; 218947; 24705; 16550; 2582; 921; 608; 83; 33; 19; 0] 11761035286
           ((2 * j - 4, 2) :: (1, 1) :: repeat (1, 2) (beta - 1))
           1). }
  apply (hsteps_trans _ (HC [6562513644; 842830717; 63025383; 11807027; 7507436; 852443; 349099; 218947; 24705; 16550; 2582; 921; 608; 83; 33; 19; 0] 11761035286 3 2 ((2 * j - 6, 2) :: (1, 1)
            :: repeat (1, 2) (beta - 1)) 1)).
  { assert (E : ((2 * j - 4 - 2, 2) :: (1, 1)
              :: repeat (1, 2) (beta - 1))
              = ((2 * j - 6, 2) :: (1, 1) :: repeat (1, 2) (beta - 1)))
      by sec_eq.
    rewrite <- E.
    apply (sTUP [6562513644; 842830717; 63025383; 11807027; 7507436; 852443; 349099; 218947; 24705; 16550; 2582; 921; 608; 83; 33; 19; 0] 11761035286
           4 (2 * j - 4) 2 ((1, 1) :: repeat (1, 2) (beta - 1)) 1);
      lia. }
  apply (hsteps_trans _ (HB [6562513644; 842830717; 63025383; 11807027; 7507436; 852443; 349099; 218947; 24705; 16550; 2582; 921; 608; 83; 33; 19; 0] 11761035286 1 (2 * j - 2)
    ((2, 2) :: (1, 1) :: repeat (1, 2) (beta - 1)) 1)).
  { replace (2 * j - 6) with (2 * (j - 4) + 2) by lia.
    replace (2 * j - 2) with (2 * (j - 4) + 6) by lia.
    apply (CLEANG_even (j - 4) [6562513644; 842830717; 63025383; 11807027; 7507436; 852443; 349099; 218947; 24705; 16550; 2582; 921; 608; 83; 33; 19; 0] 11761035286 ((1, 1) :: repeat (1, 2) (beta - 1))
           1).
    (* the floor (j - 4) + 1 <= SH20 - 1: route via j <= (SH20 + 2) *)
    apply Nat.le_trans with (j - 3).
    - lia.
    - rewrite NUM66k.
      apply Nat.sub_le_mono_r. exact Hj2. }
  apply (hsteps_trans _ (HB [11761035287; 6562513644; 842830717; 63025383; 11807027; 7507436; 852443; 349099; 218947; 24705; 16550; 2582; 921; 608; 83; 33; 19; 0] (2 * j - 1) 1 3 (repeat (1, 2) (beta - 1)) 1)).
  { replace (2 * j - 2) with (S (2 * j - 3)) by lia.
    replace (2 * j - 1) with (S (S (2 * j - 3))) by lia.
    rewrite NUM66e'.
    apply (sTRANS2_1 [6562513644; 842830717; 63025383; 11807027; 7507436; 852443; 349099; 218947; 24705; 16550; 2582; 921; 608; 83; 33; 19; 0]
           11761035286 (2 * j - 3) 1 (repeat (1, 2) (beta - 1)) 1); lia. }
  replace (2 * j + beta - 2) with (2 * j - 1 + (beta - 1)) by lia.
  apply (CASCADE_POPFIN [11761035287; 6562513644; 842830717; 63025383; 11807027; 7507436; 852443; 349099; 218947; 24705; 16550; 2582; 921; 608; 83; 33; 19; 0] (2 * j - 1) beta); lia.
Qed.

(* ----------------------------------------------------------------- *)
(* TAIL2_END21: the strictly smaller residual core -- the totality  *)
(* of the TOP20 state for r20 = 2 * j, j >= 11761035290                *)
(* (r20 >= 23522070578), where the GRIND21 pair (r20 - 6, 2) at       *)
(* counter 11761035286 takes the DIPDESC boundary a twenty-first      *)
(* time.  A Definition (lemma parameter), never an axiom.          *)
(* ----------------------------------------------------------------- *)

Definition TAIL2_END21 : Prop :=
  forall j beta, 11761035290 <= j -> 2 <= beta ->
  exists pb A, beta <= A /\
    hsteps (HB [842830717; 63025383; 11807027; 7507436; 852443; 349099; 218947; 24705; 16550; 2582; 921; 608; 83; 33; 19; 0] 6562513644 1 11761035287
              ((2 * j, 2) :: (1, 1) :: repeat (1, 2) (beta - 1)) 1)
           (HB pb A 1 (2 * beta + 1) [] 1).

(* ----------------------------------------------------------------- *)
(* TAIL2_END20_of66: TAIL2_END20, modulo TAIL2_END21.  The j-range *)
(* splits at r20 = 2 * (j - 4879104353): the three small cases           *)
(* and band 20 are proved above; j - 4879104353 >= 11761035290 is the       *)
(* core.                                                            *)
(* ----------------------------------------------------------------- *)

Lemma TAIL2_END20_of66 : TAIL2_END21 -> TAIL2_END20.
Proof.
  intros H19 j beta Hj Hb.
  pose proof (TOP66_TO_TOP20 j beta Hj Hb) as Htop.
  destruct (le_lt_dec 11761035290 (j - 4879104353)) as [Hbig | Hsmall].
  - (* j20 = j - 4879104353 >= 11761035290: the core *)
    destruct (H19 (j - 4879104353) beta Hbig Hb)
      as [pb [A [Ha Hsteps]]].
    exists pb, A. split; [exact Ha |].
    exact (hsteps_trans _ _ _ Htop Hsteps).
  - destruct (le_lt_dec 4 (j - 4879104353)) as [Hband | Htiny].
    + (* band 20: j20 = j - 4879104353, 4 <= j20 <= (SH20 + 2) *)
      exists [11761035287; 6562513644; 842830717; 63025383; 11807027; 7507436; 852443; 349099; 218947; 24705; 16550; 2582; 921; 608; 83; 33; 19; 0],
        (2 * (j - 4879104353) + beta - 2).
      split; [lia |].
      assert (Hj2 : j - 4879104353 <= (11761035287 + 2)).
      { rewrite NUM66m in Hsmall.
        apply (proj1 (Nat.lt_succ_r _ _) Hsmall). }
      exact (hsteps_trans _ _ _ Htop
               (TOP66_BAND (j - 4879104353) beta Hband Hj2 Hb)).
    + (* tiny: j20 = j - 4879104353 <= 3; j20 >= 1 since 4879104354 <= j *)
      destruct (Nat.eq_dec (j - 4879104353) 1) as [He | Hne].
      * (* r20 = 2 *)
        rewrite He in Htop.
        exists [6562513645; 842830717; 63025383; 11807027; 7507436; 852443; 349099; 218947; 24705; 16550; 2582; 921; 608; 83; 33; 19; 0],
          (11761035288 + (beta - 1)).
        split; [rewrite NUM66n; lia |].
        exact (hsteps_trans _ _ _ Htop (TOP66_2 beta Hb)).
      * destruct (Nat.eq_dec (j - 4879104353) 2) as [He | Hne'].
        -- (* r20 = 4 *)
           rewrite He in Htop.
           exists [11761035287; 6562513644; 842830717; 63025383; 11807027; 7507436; 852443; 349099; 218947; 24705; 16550; 2582; 921; 608; 83; 33; 19; 0], (beta + 2).
           split; [lia |].
           exact (hsteps_trans _ _ _ Htop (TOP66_4 beta Hb)).
        -- destruct (Nat.eq_dec (j - 4879104353) 3) as [He | Hne''].
           ++ (* r20 = 6 *)
              rewrite He in Htop.
              exists [11761035287; 6562513644; 842830717; 63025383; 11807027; 7507436; 852443; 349099; 218947; 24705; 16550; 2582; 921; 608; 83; 33; 19; 0], (beta + 4).
              split; [lia |].
              exact (hsteps_trans _ _ _ Htop (TOP66_6 beta Hb)).
           ++ (* j20 = 0, contradicting 4879104354 <= j *)
              exfalso.
              assert (H0 : j - 4879104353 = 0) by lia.
              rewrite NUM66m2 in Hj.
              lia.
Qed.

(* ----------------------------------------------------------------- *)
(* ESC_ERA_LAW_66: the phase-8 ESC era law at every even            *)
(* R >= 1278 (M >= 616), modulo TAIL2_END21 alone.                  *)
(* ----------------------------------------------------------------- *)

Lemma ESC_ERA_LAW_66 : TAIL2_END21 ->
  forall M beta, 616 <= M -> 2 <= beta ->
  exists n c pb a,
    run n (esc_src (2 * M + 52) (beta - 2)) = Some c
    /\ cfg_sim c (rcsec (false :: repeat true (S a) ++ enc pb)
                        (2 * beta + 2) [(1, 2)])
    /\ beta <= a.
Proof.
  intros H M beta HM Hb.
  apply (ESC_ERA_LAW_65 (TAIL2_END20_of66 H) M beta HM Hb).
Qed.

(* ----------------------------------------------------------------- *)
(* Assumption audit                                                  *)
(* ----------------------------------------------------------------- *)
Print Assumptions TOP66_BAND.
Print Assumptions TAIL2_END20_of66.
Print Assumptions ESC_ERA_LAW_66.
