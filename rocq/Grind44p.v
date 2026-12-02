(* ================================================================= *)
(* Phase 76 (tail): the TOP30 closings, the residual core          *)
(* TAIL2_END31, TAIL2_END30_of76 and ESC_ERA_LAW_76.  Mirrors      *)
(* Grind43p.v at the TOP30 constants.                              *)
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
               Grind43a Grind43ab Grind43h Grind43l Grind43m Grind43n
               Grind43o Grind43p
               Grind44a Grind44ab Grind44h Grind44l Grind44m Grind44n
               Grind44o.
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

Lemma TOP76_BAND : forall j beta, 4 <= j -> j <= (18687013175381 + 2) -> 2 <= beta ->
  hsteps (HB [1959700014303; 325047868718; 54625962029; 7334756709; 4984960966; 738785132; 53365157; 10530727; 5292201; 1451615; 783327; 268955; 145038; 12518; 1604; 185; 122; 20; 0] 11684714049078 1 18687013175381
            ((2 * j, 2) :: (1, 1) :: repeat (1, 2) (beta - 1)) 1)
         (HB [18687013175381; 11684714049078; 1959700014303; 325047868718; 54625962029; 7334756709; 4984960966; 738785132; 53365157; 10530727; 5292201; 1451615; 783327; 268955; 145038; 12518; 1604; 185; 122; 20; 0]
            (2 * j + beta - 2) 1 (2 * beta + 1) [] 1).
Proof.
  intros j beta Hj1 Hj2 Hb.
  apply (hsteps_trans _ (HC [1959700014303; 325047868718; 54625962029; 7334756709; 4984960966; 738785132; 53365157; 10530727; 5292201; 1451615; 783327; 268955; 145038; 12518; 1604; 185; 122; 20; 0]
    11684714049078 18687013175380 2 ((2 * j - 2, 2) :: (1, 1)
            :: repeat (1, 2) (beta - 1)) 1)).
  { rewrite NUM76h.
    apply (sTUP [1959700014303; 325047868718; 54625962029; 7334756709; 4984960966; 738785132; 53365157; 10530727; 5292201; 1451615; 783327; 268955; 145038; 12518; 1604; 185; 122; 20; 0] 11684714049078 18687013175381
           (2 * j) 2 ((1, 1) :: repeat (1, 2) (beta - 1)) 1);
      [exact S76h0 | lia]. }
  apply (hsteps_trans _ (HB [1959700014303; 325047868718; 54625962029; 7334756709; 4984960966; 738785132; 53365157; 10530727; 5292201; 1451615; 783327; 268955; 145038; 12518; 1604; 185; 122; 20; 0]
    11684714049077 1 18687013175380 ((2, 2) :: (2 * j - 2, 2) :: (1, 1)
            :: repeat (1, 2) (beta - 1)) 1)).
  { rewrite NUM76a. rewrite NUM76b.
    apply (hGRIND_even 9343506587688 [1959700014303; 325047868718; 54625962029; 7334756709; 4984960966; 738785132; 53365157; 10530727; 5292201; 1451615; 783327; 268955; 145038; 12518; 1604; 185; 122; 20; 0]
           11684714049077 ((2 * j - 2, 2) :: (1, 1)
           :: repeat (1, 2) (beta - 1)) 1);
      [exact S76g1 | exact S76g2]. }
  apply (hsteps_trans _ (HC [11684714049078; 1959700014303; 325047868718; 54625962029; 7334756709; 4984960966; 738785132; 53365157; 10530727; 5292201; 1451615; 783327; 268955; 145038; 12518; 1604; 185; 122; 20; 0] 18687013175380 1 2 ((2 * j - 4, 2) :: (1, 1)
            :: repeat (1, 2) (beta - 1)) 1)).
  { rewrite NUM76i'. rewrite NUM76b.
    assert (E : ((2 * j - 2 - 2, 2) :: (1, 1)
              :: repeat (1, 2) (beta - 1))
              = ((2 * j - 4, 2) :: (1, 1) :: repeat (1, 2) (beta - 1)))
      by sec_eq.
    rewrite <- E.
    apply (sTUP2_1 [1959700014303; 325047868718; 54625962029; 7334756709; 4984960966; 738785132; 53365157; 10530727; 5292201; 1451615; 783327; 268955; 145038; 12518; 1604; 185; 122; 20; 0] 11684714049077
           18687013175379 (2 * j - 2) ((1, 1) :: repeat (1, 2) (beta - 1))
           1); lia. }
  apply (hsteps_trans _ (HB [11684714049078; 1959700014303; 325047868718; 54625962029; 7334756709; 4984960966; 738785132; 53365157; 10530727; 5292201; 1451615; 783327; 268955; 145038; 12518; 1604; 185; 122; 20; 0] 18687013175380 1 4 ((2 * j - 4, 2) :: (1, 1)
            :: repeat (1, 2) (beta - 1)) 1)).
  { apply (sTDN [11684714049078; 1959700014303; 325047868718; 54625962029; 7334756709; 4984960966; 738785132; 53365157; 10530727; 5292201; 1451615; 783327; 268955; 145038; 12518; 1604; 185; 122; 20; 0] 18687013175380
           ((2 * j - 4, 2) :: (1, 1) :: repeat (1, 2) (beta - 1))
           1). }
  apply (hsteps_trans _ (HC [11684714049078; 1959700014303; 325047868718; 54625962029; 7334756709; 4984960966; 738785132; 53365157; 10530727; 5292201; 1451615; 783327; 268955; 145038; 12518; 1604; 185; 122; 20; 0] 18687013175380 3 2 ((2 * j - 6, 2) :: (1, 1)
            :: repeat (1, 2) (beta - 1)) 1)).
  { assert (E : ((2 * j - 4 - 2, 2) :: (1, 1)
              :: repeat (1, 2) (beta - 1))
              = ((2 * j - 6, 2) :: (1, 1) :: repeat (1, 2) (beta - 1)))
      by sec_eq.
    rewrite <- E.
    apply (sTUP [11684714049078; 1959700014303; 325047868718; 54625962029; 7334756709; 4984960966; 738785132; 53365157; 10530727; 5292201; 1451615; 783327; 268955; 145038; 12518; 1604; 185; 122; 20; 0] 18687013175380
           4 (2 * j - 4) 2 ((1, 1) :: repeat (1, 2) (beta - 1)) 1);
      lia. }
  apply (hsteps_trans _ (HB [11684714049078; 1959700014303; 325047868718; 54625962029; 7334756709; 4984960966; 738785132; 53365157; 10530727; 5292201; 1451615; 783327; 268955; 145038; 12518; 1604; 185; 122; 20; 0] 18687013175380 1 (2 * j - 2)
    ((2, 2) :: (1, 1) :: repeat (1, 2) (beta - 1)) 1)).
  { replace (2 * j - 6) with (2 * (j - 4) + 2) by lia.
    replace (2 * j - 2) with (2 * (j - 4) + 6) by lia.
    apply (CLEANG_even (j - 4) [11684714049078; 1959700014303; 325047868718; 54625962029; 7334756709; 4984960966; 738785132; 53365157; 10530727; 5292201; 1451615; 783327; 268955; 145038; 12518; 1604; 185; 122; 20; 0] 18687013175380 ((1, 1) :: repeat (1, 2) (beta - 1))
           1).
    (* the floor (j - 4) + 1 <= SH30 - 1: route via j <= (SH30 + 2) *)
    apply Nat.le_trans with (j - 3).
    - lia.
    - rewrite NUM76k.
      apply Nat.sub_le_mono_r. exact Hj2. }
  apply (hsteps_trans _ (HB [18687013175381; 11684714049078; 1959700014303; 325047868718; 54625962029; 7334756709; 4984960966; 738785132; 53365157; 10530727; 5292201; 1451615; 783327; 268955; 145038; 12518; 1604; 185; 122; 20; 0] (2 * j - 1) 1 3 (repeat (1, 2) (beta - 1)) 1)).
  { replace (2 * j - 2) with (S (2 * j - 3)) by lia.
    replace (2 * j - 1) with (S (S (2 * j - 3))) by lia.
    rewrite NUM76e'.
    apply (sTRANS2_1 [11684714049078; 1959700014303; 325047868718; 54625962029; 7334756709; 4984960966; 738785132; 53365157; 10530727; 5292201; 1451615; 783327; 268955; 145038; 12518; 1604; 185; 122; 20; 0]
           18687013175380 (2 * j - 3) 1 (repeat (1, 2) (beta - 1)) 1); lia. }
  replace (2 * j + beta - 2) with (2 * j - 1 + (beta - 1)) by lia.
  apply (CASCADE_POPFIN [18687013175381; 11684714049078; 1959700014303; 325047868718; 54625962029; 7334756709; 4984960966; 738785132; 53365157; 10530727; 5292201; 1451615; 783327; 268955; 145038; 12518; 1604; 185; 122; 20; 0] (2 * j - 1) beta); lia.
Qed.

(* ----------------------------------------------------------------- *)
(* TAIL2_END31: the strictly smaller residual core -- the totality  *)
(* of the TOP30 state for r30 = 2 * j, j >= 18687013175384                *)
(* (r30 >= 37374026350766), where the GRIND30 pair (r30 - 6, 2) at       *)
(* counter 18687013175380 takes the DIPDESC boundary a thirty-first       *)
(* time.  A Definition (lemma parameter), never an axiom.          *)
(* ----------------------------------------------------------------- *)

Definition TAIL2_END31 : Prop :=
  forall j beta, 18687013175384 <= j -> 2 <= beta ->
  exists pb A, beta <= A /\
    hsteps (HB [1959700014303; 325047868718; 54625962029; 7334756709; 4984960966; 738785132; 53365157; 10530727; 5292201; 1451615; 783327; 268955; 145038; 12518; 1604; 185; 122; 20; 0] 11684714049078 1 18687013175381
              ((2 * j, 2) :: (1, 1) :: repeat (1, 2) (beta - 1)) 1)
           (HB pb A 1 (2 * beta + 1) [] 1).

(* ----------------------------------------------------------------- *)
(* TAIL2_END30_of76: TAIL2_END30, modulo TAIL2_END31.  The j-range *)
(* splits at r30 = 2 * (j - 8516349784693): the three small cases           *)
(* and band 30 are proved above; j - 8516349784693 >= 18687013175384 is the       *)
(* core.                                                            *)
(* ----------------------------------------------------------------- *)

Lemma TAIL2_END30_of76 : TAIL2_END31 -> TAIL2_END30.
Proof.
  intros H29 j beta Hj Hb.
  pose proof (TOP76_TO_TOP30 j beta Hj Hb) as Htop.
  destruct (le_lt_dec 18687013175384 (j - 8516349784693)) as [Hbig | Hsmall].
  - (* j30 = j - 8516349784693 >= 18687013175384: the core *)
    destruct (H29 (j - 8516349784693) beta Hbig Hb)
      as [pb [A [Ha Hsteps]]].
    exists pb, A. split; [exact Ha |].
    exact (hsteps_trans _ _ _ Htop Hsteps).
  - destruct (le_lt_dec 4 (j - 8516349784693)) as [Hband | Htiny].
    + (* band 30: j30 = j - 8516349784693, 4 <= j30 <= (SH30 + 2) *)
      exists [18687013175381; 11684714049078; 1959700014303; 325047868718; 54625962029; 7334756709; 4984960966; 738785132; 53365157; 10530727; 5292201; 1451615; 783327; 268955; 145038; 12518; 1604; 185; 122; 20; 0],
        (2 * (j - 8516349784693) + beta - 2).
      split; [lia |].
      assert (Hj2 : j - 8516349784693 <= (18687013175381 + 2)).
      { rewrite NUM76m in Hsmall.
        apply (proj1 (Nat.lt_succ_r _ _) Hsmall). }
      exact (hsteps_trans _ _ _ Htop
               (TOP76_BAND (j - 8516349784693) beta Hband Hj2 Hb)).
    + (* tiny: j30 = j - 8516349784693 <= 3; j30 >= 1 since 8516349784694 <= j *)
      destruct (Nat.eq_dec (j - 8516349784693) 1) as [He | Hne].
      * (* r30 = 2 *)
        rewrite He in Htop.
        exists [11684714049079; 1959700014303; 325047868718; 54625962029; 7334756709; 4984960966; 738785132; 53365157; 10530727; 5292201; 1451615; 783327; 268955; 145038; 12518; 1604; 185; 122; 20; 0],
          (18687013175382 + (beta - 1)).
        split; [rewrite NUM76n; lia |].
        exact (hsteps_trans _ _ _ Htop (TOP76_2 beta Hb)).
      * destruct (Nat.eq_dec (j - 8516349784693) 2) as [He | Hne'].
        -- (* r30 = 4 *)
           rewrite He in Htop.
           exists [18687013175381; 11684714049078; 1959700014303; 325047868718; 54625962029; 7334756709; 4984960966; 738785132; 53365157; 10530727; 5292201; 1451615; 783327; 268955; 145038; 12518; 1604; 185; 122; 20; 0], (beta + 2).
           split; [lia |].
           exact (hsteps_trans _ _ _ Htop (TOP76_4 beta Hb)).
        -- destruct (Nat.eq_dec (j - 8516349784693) 3) as [He | Hne''].
           ++ (* r30 = 6 *)
              rewrite He in Htop.
              exists [18687013175381; 11684714049078; 1959700014303; 325047868718; 54625962029; 7334756709; 4984960966; 738785132; 53365157; 10530727; 5292201; 1451615; 783327; 268955; 145038; 12518; 1604; 185; 122; 20; 0], (beta + 4).
              split; [lia |].
              exact (hsteps_trans _ _ _ Htop (TOP76_6 beta Hb)).
           ++ (* j30 = 0, contradicting 8516349784694 <= j *)
              exfalso.
              assert (H0 : j - 8516349784693 = 0) by lia.
              rewrite NUM76m2 in Hj.
              lia.
Qed.

(* ----------------------------------------------------------------- *)
(* ESC_ERA_LAW_76: the phase-8 ESC era law at every even            *)
(* R >= 1278 (M >= 616), modulo TAIL2_END31 alone.                  *)
(* ----------------------------------------------------------------- *)

Lemma ESC_ERA_LAW_76 : TAIL2_END31 ->
  forall M beta, 616 <= M -> 2 <= beta ->
  exists n c pb a,
    run n (esc_src (2 * M + 52) (beta - 2)) = Some c
    /\ cfg_sim c (rcsec (false :: repeat true (S a) ++ enc pb)
                        (2 * beta + 2) [(1, 2)])
    /\ beta <= a.
Proof.
  intros H M beta HM Hb.
  apply (ESC_ERA_LAW_75 (TAIL2_END30_of76 H) M beta HM Hb).
Qed.

(* ----------------------------------------------------------------- *)
(* Assumption audit                                                  *)
(* ----------------------------------------------------------------- *)
Print Assumptions TOP76_BAND.
Print Assumptions TAIL2_END30_of76.
Print Assumptions ESC_ERA_LAW_76.
