(* ================================================================= *)
(* Phase 73 (tail): the TOP27 closings, the residual core          *)
(* TAIL2_END28, TAIL2_END27_of73 and ESC_ERA_LAW_73.  Mirrors      *)
(* Grind40p.v at the TOP27 constants.                              *)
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
               Grind40a Grind40ab Grind40h Grind40l Grind40m Grind40n
               Grind40o Grind40p
               Grind41a Grind41ab Grind41h Grind41l Grind41m Grind41n
               Grind41o.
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

Lemma TOP73_BAND : forall j beta, 4 <= j -> j <= (1808013721807 + 2) -> 2 <= beta ->
  hsteps (HB [314176153701; 157288989893; 5868482479; 3006963066; 245140838; 31687688; 13880557; 8471662; 1060669; 174239; 104511; 17481; 12514; 2964; 523; 265; 14; 5] 1270499756129 1 1808013721807
            ((2 * j, 2) :: (1, 1) :: repeat (1, 2) (beta - 1)) 1)
         (HB [1808013721807; 1270499756129; 314176153701; 157288989893; 5868482479; 3006963066; 245140838; 31687688; 13880557; 8471662; 1060669; 174239; 104511; 17481; 12514; 2964; 523; 265; 14; 5]
            (2 * j + beta - 2) 1 (2 * beta + 1) [] 1).
Proof.
  intros j beta Hj1 Hj2 Hb.
  apply (hsteps_trans _ (HC [314176153701; 157288989893; 5868482479; 3006963066; 245140838; 31687688; 13880557; 8471662; 1060669; 174239; 104511; 17481; 12514; 2964; 523; 265; 14; 5]
    1270499756129 1808013721806 2 ((2 * j - 2, 2) :: (1, 1)
            :: repeat (1, 2) (beta - 1)) 1)).
  { rewrite NUM73h.
    apply (sTUP [314176153701; 157288989893; 5868482479; 3006963066; 245140838; 31687688; 13880557; 8471662; 1060669; 174239; 104511; 17481; 12514; 2964; 523; 265; 14; 5] 1270499756129 1808013721807
           (2 * j) 2 ((1, 1) :: repeat (1, 2) (beta - 1)) 1);
      [exact S73h0 | lia]. }
  apply (hsteps_trans _ (HB [314176153701; 157288989893; 5868482479; 3006963066; 245140838; 31687688; 13880557; 8471662; 1060669; 174239; 104511; 17481; 12514; 2964; 523; 265; 14; 5]
    1270499756128 1 1808013721806 ((2, 2) :: (2 * j - 2, 2) :: (1, 1)
            :: repeat (1, 2) (beta - 1)) 1)).
  { rewrite NUM73a. rewrite NUM73b.
    apply (hGRIND_even 904006860901 [314176153701; 157288989893; 5868482479; 3006963066; 245140838; 31687688; 13880557; 8471662; 1060669; 174239; 104511; 17481; 12514; 2964; 523; 265; 14; 5]
           1270499756128 ((2 * j - 2, 2) :: (1, 1)
           :: repeat (1, 2) (beta - 1)) 1);
      [exact S73g1 | exact S73g2]. }
  apply (hsteps_trans _ (HC [1270499756129; 314176153701; 157288989893; 5868482479; 3006963066; 245140838; 31687688; 13880557; 8471662; 1060669; 174239; 104511; 17481; 12514; 2964; 523; 265; 14; 5] 1808013721806 1 2 ((2 * j - 4, 2) :: (1, 1)
            :: repeat (1, 2) (beta - 1)) 1)).
  { rewrite NUM73i'. rewrite NUM73b.
    assert (E : ((2 * j - 2 - 2, 2) :: (1, 1)
              :: repeat (1, 2) (beta - 1))
              = ((2 * j - 4, 2) :: (1, 1) :: repeat (1, 2) (beta - 1)))
      by sec_eq.
    rewrite <- E.
    apply (sTUP2_1 [314176153701; 157288989893; 5868482479; 3006963066; 245140838; 31687688; 13880557; 8471662; 1060669; 174239; 104511; 17481; 12514; 2964; 523; 265; 14; 5] 1270499756128
           1808013721805 (2 * j - 2) ((1, 1) :: repeat (1, 2) (beta - 1))
           1); lia. }
  apply (hsteps_trans _ (HB [1270499756129; 314176153701; 157288989893; 5868482479; 3006963066; 245140838; 31687688; 13880557; 8471662; 1060669; 174239; 104511; 17481; 12514; 2964; 523; 265; 14; 5] 1808013721806 1 4 ((2 * j - 4, 2) :: (1, 1)
            :: repeat (1, 2) (beta - 1)) 1)).
  { apply (sTDN [1270499756129; 314176153701; 157288989893; 5868482479; 3006963066; 245140838; 31687688; 13880557; 8471662; 1060669; 174239; 104511; 17481; 12514; 2964; 523; 265; 14; 5] 1808013721806
           ((2 * j - 4, 2) :: (1, 1) :: repeat (1, 2) (beta - 1))
           1). }
  apply (hsteps_trans _ (HC [1270499756129; 314176153701; 157288989893; 5868482479; 3006963066; 245140838; 31687688; 13880557; 8471662; 1060669; 174239; 104511; 17481; 12514; 2964; 523; 265; 14; 5] 1808013721806 3 2 ((2 * j - 6, 2) :: (1, 1)
            :: repeat (1, 2) (beta - 1)) 1)).
  { assert (E : ((2 * j - 4 - 2, 2) :: (1, 1)
              :: repeat (1, 2) (beta - 1))
              = ((2 * j - 6, 2) :: (1, 1) :: repeat (1, 2) (beta - 1)))
      by sec_eq.
    rewrite <- E.
    apply (sTUP [1270499756129; 314176153701; 157288989893; 5868482479; 3006963066; 245140838; 31687688; 13880557; 8471662; 1060669; 174239; 104511; 17481; 12514; 2964; 523; 265; 14; 5] 1808013721806
           4 (2 * j - 4) 2 ((1, 1) :: repeat (1, 2) (beta - 1)) 1);
      lia. }
  apply (hsteps_trans _ (HB [1270499756129; 314176153701; 157288989893; 5868482479; 3006963066; 245140838; 31687688; 13880557; 8471662; 1060669; 174239; 104511; 17481; 12514; 2964; 523; 265; 14; 5] 1808013721806 1 (2 * j - 2)
    ((2, 2) :: (1, 1) :: repeat (1, 2) (beta - 1)) 1)).
  { replace (2 * j - 6) with (2 * (j - 4) + 2) by lia.
    replace (2 * j - 2) with (2 * (j - 4) + 6) by lia.
    apply (CLEANG_even (j - 4) [1270499756129; 314176153701; 157288989893; 5868482479; 3006963066; 245140838; 31687688; 13880557; 8471662; 1060669; 174239; 104511; 17481; 12514; 2964; 523; 265; 14; 5] 1808013721806 ((1, 1) :: repeat (1, 2) (beta - 1))
           1).
    (* the floor (j - 4) + 1 <= SH27 - 1: route via j <= (SH27 + 2) *)
    apply Nat.le_trans with (j - 3).
    - lia.
    - rewrite NUM73k.
      apply Nat.sub_le_mono_r. exact Hj2. }
  apply (hsteps_trans _ (HB [1808013721807; 1270499756129; 314176153701; 157288989893; 5868482479; 3006963066; 245140838; 31687688; 13880557; 8471662; 1060669; 174239; 104511; 17481; 12514; 2964; 523; 265; 14; 5] (2 * j - 1) 1 3 (repeat (1, 2) (beta - 1)) 1)).
  { replace (2 * j - 2) with (S (2 * j - 3)) by lia.
    replace (2 * j - 1) with (S (S (2 * j - 3))) by lia.
    rewrite NUM73e'.
    apply (sTRANS2_1 [1270499756129; 314176153701; 157288989893; 5868482479; 3006963066; 245140838; 31687688; 13880557; 8471662; 1060669; 174239; 104511; 17481; 12514; 2964; 523; 265; 14; 5]
           1808013721806 (2 * j - 3) 1 (repeat (1, 2) (beta - 1)) 1); lia. }
  replace (2 * j + beta - 2) with (2 * j - 1 + (beta - 1)) by lia.
  apply (CASCADE_POPFIN [1808013721807; 1270499756129; 314176153701; 157288989893; 5868482479; 3006963066; 245140838; 31687688; 13880557; 8471662; 1060669; 174239; 104511; 17481; 12514; 2964; 523; 265; 14; 5] (2 * j - 1) beta); lia.
Qed.

(* ----------------------------------------------------------------- *)
(* TAIL2_END28: the strictly smaller residual core -- the totality  *)
(* of the TOP27 state for r27 = 2 * j, j >= 1808013721810                *)
(* (r27 >= 3616027443618), where the GRIND27 pair (r27 - 6, 2) at       *)
(* counter 1808013721806 takes the DIPDESC boundary a twenty-eighth       *)
(* time.  A Definition (lemma parameter), never an axiom.          *)
(* ----------------------------------------------------------------- *)

Definition TAIL2_END28 : Prop :=
  forall j beta, 1808013721810 <= j -> 2 <= beta ->
  exists pb A, beta <= A /\
    hsteps (HB [314176153701; 157288989893; 5868482479; 3006963066; 245140838; 31687688; 13880557; 8471662; 1060669; 174239; 104511; 17481; 12514; 2964; 523; 265; 14; 5] 1270499756129 1 1808013721807
              ((2 * j, 2) :: (1, 1) :: repeat (1, 2) (beta - 1)) 1)
           (HB pb A 1 (2 * beta + 1) [] 1).

(* ----------------------------------------------------------------- *)
(* TAIL2_END27_of73: TAIL2_END27, modulo TAIL2_END28.  The j-range *)
(* splits at r27 = 2 * (j - 904006860903): the three small cases           *)
(* and band 27 are proved above; j - 904006860903 >= 1808013721810 is the       *)
(* core.                                                            *)
(* ----------------------------------------------------------------- *)

Lemma TAIL2_END27_of73 : TAIL2_END28 -> TAIL2_END27.
Proof.
  intros H26 j beta Hj Hb.
  pose proof (TOP73_TO_TOP27 j beta Hj Hb) as Htop.
  destruct (le_lt_dec 1808013721810 (j - 904006860903)) as [Hbig | Hsmall].
  - (* j27 = j - 904006860903 >= 1808013721810: the core *)
    destruct (H26 (j - 904006860903) beta Hbig Hb)
      as [pb [A [Ha Hsteps]]].
    exists pb, A. split; [exact Ha |].
    exact (hsteps_trans _ _ _ Htop Hsteps).
  - destruct (le_lt_dec 4 (j - 904006860903)) as [Hband | Htiny].
    + (* band 27: j27 = j - 904006860903, 4 <= j27 <= (SH27 + 2) *)
      exists [1808013721807; 1270499756129; 314176153701; 157288989893; 5868482479; 3006963066; 245140838; 31687688; 13880557; 8471662; 1060669; 174239; 104511; 17481; 12514; 2964; 523; 265; 14; 5],
        (2 * (j - 904006860903) + beta - 2).
      split; [lia |].
      assert (Hj2 : j - 904006860903 <= (1808013721807 + 2)).
      { rewrite NUM73m in Hsmall.
        apply (proj1 (Nat.lt_succ_r _ _) Hsmall). }
      exact (hsteps_trans _ _ _ Htop
               (TOP73_BAND (j - 904006860903) beta Hband Hj2 Hb)).
    + (* tiny: j27 = j - 904006860903 <= 3; j27 >= 1 since 904006860904 <= j *)
      destruct (Nat.eq_dec (j - 904006860903) 1) as [He | Hne].
      * (* r27 = 2 *)
        rewrite He in Htop.
        exists [1270499756130; 314176153701; 157288989893; 5868482479; 3006963066; 245140838; 31687688; 13880557; 8471662; 1060669; 174239; 104511; 17481; 12514; 2964; 523; 265; 14; 5],
          (1808013721808 + (beta - 1)).
        split; [rewrite NUM73n; lia |].
        exact (hsteps_trans _ _ _ Htop (TOP73_2 beta Hb)).
      * destruct (Nat.eq_dec (j - 904006860903) 2) as [He | Hne'].
        -- (* r27 = 4 *)
           rewrite He in Htop.
           exists [1808013721807; 1270499756129; 314176153701; 157288989893; 5868482479; 3006963066; 245140838; 31687688; 13880557; 8471662; 1060669; 174239; 104511; 17481; 12514; 2964; 523; 265; 14; 5], (beta + 2).
           split; [lia |].
           exact (hsteps_trans _ _ _ Htop (TOP73_4 beta Hb)).
        -- destruct (Nat.eq_dec (j - 904006860903) 3) as [He | Hne''].
           ++ (* r27 = 6 *)
              rewrite He in Htop.
              exists [1808013721807; 1270499756129; 314176153701; 157288989893; 5868482479; 3006963066; 245140838; 31687688; 13880557; 8471662; 1060669; 174239; 104511; 17481; 12514; 2964; 523; 265; 14; 5], (beta + 4).
              split; [lia |].
              exact (hsteps_trans _ _ _ Htop (TOP73_6 beta Hb)).
           ++ (* j27 = 0, contradicting 904006860904 <= j *)
              exfalso.
              assert (H0 : j - 904006860903 = 0) by lia.
              rewrite NUM73m2 in Hj.
              lia.
Qed.

(* ----------------------------------------------------------------- *)
(* ESC_ERA_LAW_73: the phase-8 ESC era law at every even            *)
(* R >= 1278 (M >= 616), modulo TAIL2_END28 alone.                  *)
(* ----------------------------------------------------------------- *)

Lemma ESC_ERA_LAW_73 : TAIL2_END28 ->
  forall M beta, 616 <= M -> 2 <= beta ->
  exists n c pb a,
    run n (esc_src (2 * M + 52) (beta - 2)) = Some c
    /\ cfg_sim c (rcsec (false :: repeat true (S a) ++ enc pb)
                        (2 * beta + 2) [(1, 2)])
    /\ beta <= a.
Proof.
  intros H M beta HM Hb.
  apply (ESC_ERA_LAW_72 (TAIL2_END27_of73 H) M beta HM Hb).
Qed.

(* ----------------------------------------------------------------- *)
(* Assumption audit                                                  *)
(* ----------------------------------------------------------------- *)
Print Assumptions TOP73_BAND.
Print Assumptions TAIL2_END27_of73.
Print Assumptions ESC_ERA_LAW_73.
