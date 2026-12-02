(* ================================================================= *)
(* Phase 77 (tail): the TOP31 closings, the residual core          *)
(* TAIL2_END32, TAIL2_END31_of77 and ESC_ERA_LAW_77.  Mirrors      *)
(* Grind44p.v at the TOP31 constants.                              *)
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
               Grind44a Grind44ab Grind44h Grind44l Grind44m Grind44n
               Grind44o Grind44p
               Grind45a Grind45ab Grind45h Grind45l Grind45m Grind45n
               Grind45o.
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

Lemma TOP77_BAND : forall j beta, 4 <= j -> j <= (37374026350767 + 2) -> 2 <= beta ->
  hsteps (HB [3919400028609; 2175495958960; 116586680769; 59610922995; 738785132; 53365157; 10530727; 5292201; 1451615; 783327; 268955; 145038; 12518; 1604; 185; 122; 20; 0] 26452327195851 1 37374026350767
            ((2 * j, 2) :: (1, 1) :: repeat (1, 2) (beta - 1)) 1)
         (HB [37374026350767; 26452327195851; 3919400028609; 2175495958960; 116586680769; 59610922995; 738785132; 53365157; 10530727; 5292201; 1451615; 783327; 268955; 145038; 12518; 1604; 185; 122; 20; 0]
            (2 * j + beta - 2) 1 (2 * beta + 1) [] 1).
Proof.
  intros j beta Hj1 Hj2 Hb.
  apply (hsteps_trans _ (HC [3919400028609; 2175495958960; 116586680769; 59610922995; 738785132; 53365157; 10530727; 5292201; 1451615; 783327; 268955; 145038; 12518; 1604; 185; 122; 20; 0]
    26452327195851 37374026350766 2 ((2 * j - 2, 2) :: (1, 1)
            :: repeat (1, 2) (beta - 1)) 1)).
  { rewrite NUM77h.
    apply (sTUP [3919400028609; 2175495958960; 116586680769; 59610922995; 738785132; 53365157; 10530727; 5292201; 1451615; 783327; 268955; 145038; 12518; 1604; 185; 122; 20; 0] 26452327195851 37374026350767
           (2 * j) 2 ((1, 1) :: repeat (1, 2) (beta - 1)) 1);
      [exact S77h0 | lia]. }
  apply (hsteps_trans _ (HB [3919400028609; 2175495958960; 116586680769; 59610922995; 738785132; 53365157; 10530727; 5292201; 1451615; 783327; 268955; 145038; 12518; 1604; 185; 122; 20; 0]
    26452327195850 1 37374026350766 ((2, 2) :: (2 * j - 2, 2) :: (1, 1)
            :: repeat (1, 2) (beta - 1)) 1)).
  { rewrite NUM77a. rewrite NUM77b.
    apply (hGRIND_even 18687013175381 [3919400028609; 2175495958960; 116586680769; 59610922995; 738785132; 53365157; 10530727; 5292201; 1451615; 783327; 268955; 145038; 12518; 1604; 185; 122; 20; 0]
           26452327195850 ((2 * j - 2, 2) :: (1, 1)
           :: repeat (1, 2) (beta - 1)) 1);
      [exact S77g1 | exact S77g2]. }
  apply (hsteps_trans _ (HC [26452327195851; 3919400028609; 2175495958960; 116586680769; 59610922995; 738785132; 53365157; 10530727; 5292201; 1451615; 783327; 268955; 145038; 12518; 1604; 185; 122; 20; 0] 37374026350766 1 2 ((2 * j - 4, 2) :: (1, 1)
            :: repeat (1, 2) (beta - 1)) 1)).
  { rewrite NUM77i'. rewrite NUM77b.
    assert (E : ((2 * j - 2 - 2, 2) :: (1, 1)
              :: repeat (1, 2) (beta - 1))
              = ((2 * j - 4, 2) :: (1, 1) :: repeat (1, 2) (beta - 1)))
      by sec_eq.
    rewrite <- E.
    apply (sTUP2_1 [3919400028609; 2175495958960; 116586680769; 59610922995; 738785132; 53365157; 10530727; 5292201; 1451615; 783327; 268955; 145038; 12518; 1604; 185; 122; 20; 0] 26452327195850
           37374026350765 (2 * j - 2) ((1, 1) :: repeat (1, 2) (beta - 1))
           1); lia. }
  apply (hsteps_trans _ (HB [26452327195851; 3919400028609; 2175495958960; 116586680769; 59610922995; 738785132; 53365157; 10530727; 5292201; 1451615; 783327; 268955; 145038; 12518; 1604; 185; 122; 20; 0] 37374026350766 1 4 ((2 * j - 4, 2) :: (1, 1)
            :: repeat (1, 2) (beta - 1)) 1)).
  { apply (sTDN [26452327195851; 3919400028609; 2175495958960; 116586680769; 59610922995; 738785132; 53365157; 10530727; 5292201; 1451615; 783327; 268955; 145038; 12518; 1604; 185; 122; 20; 0] 37374026350766
           ((2 * j - 4, 2) :: (1, 1) :: repeat (1, 2) (beta - 1))
           1). }
  apply (hsteps_trans _ (HC [26452327195851; 3919400028609; 2175495958960; 116586680769; 59610922995; 738785132; 53365157; 10530727; 5292201; 1451615; 783327; 268955; 145038; 12518; 1604; 185; 122; 20; 0] 37374026350766 3 2 ((2 * j - 6, 2) :: (1, 1)
            :: repeat (1, 2) (beta - 1)) 1)).
  { assert (E : ((2 * j - 4 - 2, 2) :: (1, 1)
              :: repeat (1, 2) (beta - 1))
              = ((2 * j - 6, 2) :: (1, 1) :: repeat (1, 2) (beta - 1)))
      by sec_eq.
    rewrite <- E.
    apply (sTUP [26452327195851; 3919400028609; 2175495958960; 116586680769; 59610922995; 738785132; 53365157; 10530727; 5292201; 1451615; 783327; 268955; 145038; 12518; 1604; 185; 122; 20; 0] 37374026350766
           4 (2 * j - 4) 2 ((1, 1) :: repeat (1, 2) (beta - 1)) 1);
      lia. }
  apply (hsteps_trans _ (HB [26452327195851; 3919400028609; 2175495958960; 116586680769; 59610922995; 738785132; 53365157; 10530727; 5292201; 1451615; 783327; 268955; 145038; 12518; 1604; 185; 122; 20; 0] 37374026350766 1 (2 * j - 2)
    ((2, 2) :: (1, 1) :: repeat (1, 2) (beta - 1)) 1)).
  { replace (2 * j - 6) with (2 * (j - 4) + 2) by lia.
    replace (2 * j - 2) with (2 * (j - 4) + 6) by lia.
    apply (CLEANG_even (j - 4) [26452327195851; 3919400028609; 2175495958960; 116586680769; 59610922995; 738785132; 53365157; 10530727; 5292201; 1451615; 783327; 268955; 145038; 12518; 1604; 185; 122; 20; 0] 37374026350766 ((1, 1) :: repeat (1, 2) (beta - 1))
           1).
    (* the floor (j - 4) + 1 <= SH31 - 1: route via j <= (SH31 + 2) *)
    apply Nat.le_trans with (j - 3).
    - lia.
    - rewrite NUM77k.
      apply Nat.sub_le_mono_r. exact Hj2. }
  apply (hsteps_trans _ (HB [37374026350767; 26452327195851; 3919400028609; 2175495958960; 116586680769; 59610922995; 738785132; 53365157; 10530727; 5292201; 1451615; 783327; 268955; 145038; 12518; 1604; 185; 122; 20; 0] (2 * j - 1) 1 3 (repeat (1, 2) (beta - 1)) 1)).
  { replace (2 * j - 2) with (S (2 * j - 3)) by lia.
    replace (2 * j - 1) with (S (S (2 * j - 3))) by lia.
    rewrite NUM77e'.
    apply (sTRANS2_1 [26452327195851; 3919400028609; 2175495958960; 116586680769; 59610922995; 738785132; 53365157; 10530727; 5292201; 1451615; 783327; 268955; 145038; 12518; 1604; 185; 122; 20; 0]
           37374026350766 (2 * j - 3) 1 (repeat (1, 2) (beta - 1)) 1); lia. }
  replace (2 * j + beta - 2) with (2 * j - 1 + (beta - 1)) by lia.
  apply (CASCADE_POPFIN [37374026350767; 26452327195851; 3919400028609; 2175495958960; 116586680769; 59610922995; 738785132; 53365157; 10530727; 5292201; 1451615; 783327; 268955; 145038; 12518; 1604; 185; 122; 20; 0] (2 * j - 1) beta); lia.
Qed.

(* ----------------------------------------------------------------- *)
(* TAIL2_END32: the strictly smaller residual core -- the totality  *)
(* of the TOP31 state for r31 = 2 * j, j >= 37374026350770                *)
(* (r31 >= 74748052701538), where the GRIND31 pair (r31 - 6, 2) at       *)
(* counter 37374026350766 takes the DIPDESC boundary a thirty-second       *)
(* time.  A Definition (lemma parameter), never an axiom.          *)
(* ----------------------------------------------------------------- *)

Definition TAIL2_END32 : Prop :=
  forall j beta, 37374026350770 <= j -> 2 <= beta ->
  exists pb A, beta <= A /\
    hsteps (HB [3919400028609; 2175495958960; 116586680769; 59610922995; 738785132; 53365157; 10530727; 5292201; 1451615; 783327; 268955; 145038; 12518; 1604; 185; 122; 20; 0] 26452327195851 1 37374026350767
              ((2 * j, 2) :: (1, 1) :: repeat (1, 2) (beta - 1)) 1)
           (HB pb A 1 (2 * beta + 1) [] 1).

(* ----------------------------------------------------------------- *)
(* TAIL2_END31_of77: TAIL2_END31, modulo TAIL2_END32.  The j-range *)
(* splits at r31 = 2 * (j - 18687013175383): the three small cases           *)
(* and band 31 are proved above; j - 18687013175383 >= 37374026350770 is the       *)
(* core.                                                            *)
(* ----------------------------------------------------------------- *)

Lemma TAIL2_END31_of77 : TAIL2_END32 -> TAIL2_END31.
Proof.
  intros H30 j beta Hj Hb.
  pose proof (TOP77_TO_TOP31 j beta Hj Hb) as Htop.
  destruct (le_lt_dec 37374026350770 (j - 18687013175383)) as [Hbig | Hsmall].
  - (* j31 = j - 18687013175383 >= 37374026350770: the core *)
    destruct (H30 (j - 18687013175383) beta Hbig Hb)
      as [pb [A [Ha Hsteps]]].
    exists pb, A. split; [exact Ha |].
    exact (hsteps_trans _ _ _ Htop Hsteps).
  - destruct (le_lt_dec 4 (j - 18687013175383)) as [Hband | Htiny].
    + (* band 31: j31 = j - 18687013175383, 4 <= j31 <= (SH31 + 2) *)
      exists [37374026350767; 26452327195851; 3919400028609; 2175495958960; 116586680769; 59610922995; 738785132; 53365157; 10530727; 5292201; 1451615; 783327; 268955; 145038; 12518; 1604; 185; 122; 20; 0],
        (2 * (j - 18687013175383) + beta - 2).
      split; [lia |].
      assert (Hj2 : j - 18687013175383 <= (37374026350767 + 2)).
      { rewrite NUM77m in Hsmall.
        apply (proj1 (Nat.lt_succ_r _ _) Hsmall). }
      exact (hsteps_trans _ _ _ Htop
               (TOP77_BAND (j - 18687013175383) beta Hband Hj2 Hb)).
    + (* tiny: j31 = j - 18687013175383 <= 3; j31 >= 1 since 18687013175384 <= j *)
      destruct (Nat.eq_dec (j - 18687013175383) 1) as [He | Hne].
      * (* r31 = 2 *)
        rewrite He in Htop.
        exists [26452327195852; 3919400028609; 2175495958960; 116586680769; 59610922995; 738785132; 53365157; 10530727; 5292201; 1451615; 783327; 268955; 145038; 12518; 1604; 185; 122; 20; 0],
          (37374026350768 + (beta - 1)).
        split; [rewrite NUM77n; lia |].
        exact (hsteps_trans _ _ _ Htop (TOP77_2 beta Hb)).
      * destruct (Nat.eq_dec (j - 18687013175383) 2) as [He | Hne'].
        -- (* r31 = 4 *)
           rewrite He in Htop.
           exists [37374026350767; 26452327195851; 3919400028609; 2175495958960; 116586680769; 59610922995; 738785132; 53365157; 10530727; 5292201; 1451615; 783327; 268955; 145038; 12518; 1604; 185; 122; 20; 0], (beta + 2).
           split; [lia |].
           exact (hsteps_trans _ _ _ Htop (TOP77_4 beta Hb)).
        -- destruct (Nat.eq_dec (j - 18687013175383) 3) as [He | Hne''].
           ++ (* r31 = 6 *)
              rewrite He in Htop.
              exists [37374026350767; 26452327195851; 3919400028609; 2175495958960; 116586680769; 59610922995; 738785132; 53365157; 10530727; 5292201; 1451615; 783327; 268955; 145038; 12518; 1604; 185; 122; 20; 0], (beta + 4).
              split; [lia |].
              exact (hsteps_trans _ _ _ Htop (TOP77_6 beta Hb)).
           ++ (* j31 = 0, contradicting 18687013175384 <= j *)
              exfalso.
              assert (H0 : j - 18687013175383 = 0) by lia.
              rewrite NUM77m2 in Hj.
              lia.
Qed.

(* ----------------------------------------------------------------- *)
(* ESC_ERA_LAW_77: the phase-8 ESC era law at every even            *)
(* R >= 1278 (M >= 616), modulo TAIL2_END32 alone.                  *)
(* ----------------------------------------------------------------- *)

Lemma ESC_ERA_LAW_77 : TAIL2_END32 ->
  forall M beta, 616 <= M -> 2 <= beta ->
  exists n c pb a,
    run n (esc_src (2 * M + 52) (beta - 2)) = Some c
    /\ cfg_sim c (rcsec (false :: repeat true (S a) ++ enc pb)
                        (2 * beta + 2) [(1, 2)])
    /\ beta <= a.
Proof.
  intros H M beta HM Hb.
  apply (ESC_ERA_LAW_76 (TAIL2_END31_of77 H) M beta HM Hb).
Qed.

(* ----------------------------------------------------------------- *)
(* Assumption audit                                                  *)
(* ----------------------------------------------------------------- *)
Print Assumptions TOP77_BAND.
Print Assumptions TAIL2_END31_of77.
Print Assumptions ESC_ERA_LAW_77.
