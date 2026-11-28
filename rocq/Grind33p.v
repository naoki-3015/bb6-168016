(* ================================================================= *)
(* Phase 65 (tail): the TOP19 closings, the residual core          *)
(* TAIL2_END20, TAIL2_END19_of65 and ESC_ERA_LAW_65.  Mirrors      *)
(* Grind32p.v at the TOP19 constants.                              *)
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
               Grind33o.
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

Lemma TOP65_BAND : forall j beta, 4 <= j -> j <= (4879104351 + 2) -> 2 <= beta ->
  hsteps (HB [739869489; 373205295; 9823275; 5805225; 994087; 525874; 62734; 13141; 6734; 532; 64; 5] 3482565561 1 4879104351
            ((2 * j, 2) :: (1, 1) :: repeat (1, 2) (beta - 1)) 1)
         (HB [4879104351; 3482565561; 739869489; 373205295; 9823275; 5805225; 994087; 525874; 62734; 13141; 6734; 532; 64; 5]
            (2 * j + beta - 2) 1 (2 * beta + 1) [] 1).
Proof.
  intros j beta Hj1 Hj2 Hb.
  apply (hsteps_trans _ (HC [739869489; 373205295; 9823275; 5805225; 994087; 525874; 62734; 13141; 6734; 532; 64; 5]
    3482565561 4879104350 2 ((2 * j - 2, 2) :: (1, 1)
            :: repeat (1, 2) (beta - 1)) 1)).
  { rewrite NUM65h.
    apply (sTUP [739869489; 373205295; 9823275; 5805225; 994087; 525874; 62734; 13141; 6734; 532; 64; 5] 3482565561 4879104351
           (2 * j) 2 ((1, 1) :: repeat (1, 2) (beta - 1)) 1);
      [exact S65h0 | lia]. }
  apply (hsteps_trans _ (HB [739869489; 373205295; 9823275; 5805225; 994087; 525874; 62734; 13141; 6734; 532; 64; 5]
    3482565560 1 4879104350 ((2, 2) :: (2 * j - 2, 2) :: (1, 1)
            :: repeat (1, 2) (beta - 1)) 1)).
  { rewrite NUM65a. rewrite NUM65b.
    apply (hGRIND_even 2439552173 [739869489; 373205295; 9823275; 5805225; 994087; 525874; 62734; 13141; 6734; 532; 64; 5]
           3482565560 ((2 * j - 2, 2) :: (1, 1)
           :: repeat (1, 2) (beta - 1)) 1);
      [exact S65g1 | exact S65g2]. }
  apply (hsteps_trans _ (HC [3482565561; 739869489; 373205295; 9823275; 5805225; 994087; 525874; 62734; 13141; 6734; 532; 64; 5] 4879104350 1 2 ((2 * j - 4, 2) :: (1, 1)
            :: repeat (1, 2) (beta - 1)) 1)).
  { rewrite NUM65i'. rewrite NUM65b.
    assert (E : ((2 * j - 2 - 2, 2) :: (1, 1)
              :: repeat (1, 2) (beta - 1))
              = ((2 * j - 4, 2) :: (1, 1) :: repeat (1, 2) (beta - 1)))
      by sec_eq.
    rewrite <- E.
    apply (sTUP2_1 [739869489; 373205295; 9823275; 5805225; 994087; 525874; 62734; 13141; 6734; 532; 64; 5] 3482565560
           4879104349 (2 * j - 2) ((1, 1) :: repeat (1, 2) (beta - 1))
           1); lia. }
  apply (hsteps_trans _ (HB [3482565561; 739869489; 373205295; 9823275; 5805225; 994087; 525874; 62734; 13141; 6734; 532; 64; 5] 4879104350 1 4 ((2 * j - 4, 2) :: (1, 1)
            :: repeat (1, 2) (beta - 1)) 1)).
  { apply (sTDN [3482565561; 739869489; 373205295; 9823275; 5805225; 994087; 525874; 62734; 13141; 6734; 532; 64; 5] 4879104350
           ((2 * j - 4, 2) :: (1, 1) :: repeat (1, 2) (beta - 1))
           1). }
  apply (hsteps_trans _ (HC [3482565561; 739869489; 373205295; 9823275; 5805225; 994087; 525874; 62734; 13141; 6734; 532; 64; 5] 4879104350 3 2 ((2 * j - 6, 2) :: (1, 1)
            :: repeat (1, 2) (beta - 1)) 1)).
  { assert (E : ((2 * j - 4 - 2, 2) :: (1, 1)
              :: repeat (1, 2) (beta - 1))
              = ((2 * j - 6, 2) :: (1, 1) :: repeat (1, 2) (beta - 1)))
      by sec_eq.
    rewrite <- E.
    apply (sTUP [3482565561; 739869489; 373205295; 9823275; 5805225; 994087; 525874; 62734; 13141; 6734; 532; 64; 5] 4879104350
           4 (2 * j - 4) 2 ((1, 1) :: repeat (1, 2) (beta - 1)) 1);
      lia. }
  apply (hsteps_trans _ (HB [3482565561; 739869489; 373205295; 9823275; 5805225; 994087; 525874; 62734; 13141; 6734; 532; 64; 5] 4879104350 1 (2 * j - 2)
    ((2, 2) :: (1, 1) :: repeat (1, 2) (beta - 1)) 1)).
  { replace (2 * j - 6) with (2 * (j - 4) + 2) by lia.
    replace (2 * j - 2) with (2 * (j - 4) + 6) by lia.
    apply (CLEANG_even (j - 4) [3482565561; 739869489; 373205295; 9823275; 5805225; 994087; 525874; 62734; 13141; 6734; 532; 64; 5] 4879104350 ((1, 1) :: repeat (1, 2) (beta - 1))
           1).
    (* the floor (j - 4) + 1 <= SH20 - 1: route via j <= (SH20 + 2) *)
    apply Nat.le_trans with (j - 3).
    - lia.
    - rewrite NUM65k.
      apply Nat.sub_le_mono_r. exact Hj2. }
  apply (hsteps_trans _ (HB [4879104351; 3482565561; 739869489; 373205295; 9823275; 5805225; 994087; 525874; 62734; 13141; 6734; 532; 64; 5] (2 * j - 1) 1 3 (repeat (1, 2) (beta - 1)) 1)).
  { replace (2 * j - 2) with (S (2 * j - 3)) by lia.
    replace (2 * j - 1) with (S (S (2 * j - 3))) by lia.
    rewrite NUM65e'.
    apply (sTRANS2_1 [3482565561; 739869489; 373205295; 9823275; 5805225; 994087; 525874; 62734; 13141; 6734; 532; 64; 5]
           4879104350 (2 * j - 3) 1 (repeat (1, 2) (beta - 1)) 1); lia. }
  replace (2 * j + beta - 2) with (2 * j - 1 + (beta - 1)) by lia.
  apply (CASCADE_POPFIN [4879104351; 3482565561; 739869489; 373205295; 9823275; 5805225; 994087; 525874; 62734; 13141; 6734; 532; 64; 5] (2 * j - 1) beta); lia.
Qed.

(* ----------------------------------------------------------------- *)
(* TAIL2_END20: the strictly smaller residual core -- the totality  *)
(* of the TOP19 state for r19 = 2 * j, j >= 4879104354                *)
(* (r19 >= 9758208706), where the GRIND20 pair (r19 - 6, 2) at       *)
(* counter 4879104350 takes the DIPDESC boundary a twentieth time.   *)
(* A Definition (lemma parameter), never an axiom.                  *)
(* ----------------------------------------------------------------- *)

Definition TAIL2_END20 : Prop :=
  forall j beta, 4879104354 <= j -> 2 <= beta ->
  exists pb A, beta <= A /\
    hsteps (HB [739869489; 373205295; 9823275; 5805225; 994087; 525874; 62734; 13141; 6734; 532; 64; 5] 3482565561 1 4879104351
              ((2 * j, 2) :: (1, 1) :: repeat (1, 2) (beta - 1)) 1)
           (HB pb A 1 (2 * beta + 1) [] 1).

(* ----------------------------------------------------------------- *)
(* TAIL2_END19_of65: TAIL2_END19, modulo TAIL2_END20.  The j-range *)
(* splits at r19 = 2 * (j - 2439552175): the three small cases      *)
(* and band 19 are proved above; j - 2439552175 >= 4879104354 is the  *)
(* core.                                                            *)
(* ----------------------------------------------------------------- *)

Lemma TAIL2_END19_of65 : TAIL2_END20 -> TAIL2_END19.
Proof.
  intros H19 j beta Hj Hb.
  pose proof (TOP65_TO_TOP19 j beta Hj Hb) as Htop.
  destruct (le_lt_dec 4879104354 (j - 2439552175)) as [Hbig | Hsmall].
  - (* j19 = j - 2439552175 >= 4879104354: the core *)
    destruct (H19 (j - 2439552175) beta Hbig Hb)
      as [pb [A [Ha Hsteps]]].
    exists pb, A. split; [exact Ha |].
    exact (hsteps_trans _ _ _ Htop Hsteps).
  - destruct (le_lt_dec 4 (j - 2439552175)) as [Hband | Htiny].
    + (* band 19: j19 = j - 2439552175, 4 <= j19 <= (SH20 + 2) *)
      exists [4879104351; 3482565561; 739869489; 373205295; 9823275; 5805225; 994087; 525874; 62734; 13141; 6734; 532; 64; 5],
        (2 * (j - 2439552175) + beta - 2).
      split; [lia |].
      assert (Hj2 : j - 2439552175 <= (4879104351 + 2)).
      { rewrite NUM65m in Hsmall.
        apply (proj1 (Nat.lt_succ_r _ _) Hsmall). }
      exact (hsteps_trans _ _ _ Htop
               (TOP65_BAND (j - 2439552175) beta Hband Hj2 Hb)).
    + (* tiny: j19 = j - 2439552175 <= 3; j19 >= 1 since 2439552176 <= j *)
      destruct (Nat.eq_dec (j - 2439552175) 1) as [He | Hne].
      * (* r19 = 2 *)
        rewrite He in Htop.
        exists [3482565562; 739869489; 373205295; 9823275; 5805225; 994087; 525874; 62734; 13141; 6734; 532; 64; 5],
          (4879104352 + (beta - 1)).
        split; [rewrite NUM65n; lia |].
        exact (hsteps_trans _ _ _ Htop (TOP65_2 beta Hb)).
      * destruct (Nat.eq_dec (j - 2439552175) 2) as [He | Hne'].
        -- (* r19 = 4 *)
           rewrite He in Htop.
           exists [4879104351; 3482565561; 739869489; 373205295; 9823275; 5805225; 994087; 525874; 62734; 13141; 6734; 532; 64; 5], (beta + 2).
           split; [lia |].
           exact (hsteps_trans _ _ _ Htop (TOP65_4 beta Hb)).
        -- destruct (Nat.eq_dec (j - 2439552175) 3) as [He | Hne''].
           ++ (* r19 = 6 *)
              rewrite He in Htop.
              exists [4879104351; 3482565561; 739869489; 373205295; 9823275; 5805225; 994087; 525874; 62734; 13141; 6734; 532; 64; 5], (beta + 4).
              split; [lia |].
              exact (hsteps_trans _ _ _ Htop (TOP65_6 beta Hb)).
           ++ (* j19 = 0, contradicting 2439552176 <= j *)
              exfalso.
              assert (H0 : j - 2439552175 = 0) by lia.
              rewrite NUM65m2 in Hj.
              lia.
Qed.

(* ----------------------------------------------------------------- *)
(* ESC_ERA_LAW_65: the phase-8 ESC era law at every even            *)
(* R >= 1278 (M >= 616), modulo TAIL2_END20 alone.                  *)
(* ----------------------------------------------------------------- *)

Lemma ESC_ERA_LAW_65 : TAIL2_END20 ->
  forall M beta, 616 <= M -> 2 <= beta ->
  exists n c pb a,
    run n (esc_src (2 * M + 52) (beta - 2)) = Some c
    /\ cfg_sim c (rcsec (false :: repeat true (S a) ++ enc pb)
                        (2 * beta + 2) [(1, 2)])
    /\ beta <= a.
Proof.
  intros H M beta HM Hb.
  apply (ESC_ERA_LAW_64 (TAIL2_END19_of65 H) M beta HM Hb).
Qed.

(* ----------------------------------------------------------------- *)
(* Assumption audit                                                  *)
(* ----------------------------------------------------------------- *)
Print Assumptions TOP65_BAND.
Print Assumptions TAIL2_END19_of65.
Print Assumptions ESC_ERA_LAW_65.
