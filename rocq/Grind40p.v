(* ================================================================= *)
(* Phase 72 (tail): the TOP26 closings, the residual core          *)
(* TAIL2_END27, TAIL2_END26_of72 and ESC_ERA_LAW_72.  Mirrors      *)
(* Grind39p.v at the TOP26 constants.                              *)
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
               Grind39a Grind39ab Grind39h Grind39l Grind39m Grind39n
               Grind39o Grind39p
               Grind40a Grind40ab Grind40h Grind40l Grind40m Grind40n
               Grind40o.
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

Lemma TOP72_BAND : forall j beta, 4 <= j -> j <= (904006860901 + 2) -> 2 <= beta ->
  hsteps (HB [145941053091; 22294047517; 11347936802; 5868482479; 3006963066; 245140838; 31687688; 13880557; 8471662; 1060669; 174239; 104511; 17481; 12514; 2964; 523; 265; 14; 5] 658375001412 1 904006860901
            ((2 * j, 2) :: (1, 1) :: repeat (1, 2) (beta - 1)) 1)
         (HB [904006860901; 658375001412; 145941053091; 22294047517; 11347936802; 5868482479; 3006963066; 245140838; 31687688; 13880557; 8471662; 1060669; 174239; 104511; 17481; 12514; 2964; 523; 265; 14; 5]
            (2 * j + beta - 2) 1 (2 * beta + 1) [] 1).
Proof.
  intros j beta Hj1 Hj2 Hb.
  apply (hsteps_trans _ (HC [145941053091; 22294047517; 11347936802; 5868482479; 3006963066; 245140838; 31687688; 13880557; 8471662; 1060669; 174239; 104511; 17481; 12514; 2964; 523; 265; 14; 5]
    658375001412 904006860900 2 ((2 * j - 2, 2) :: (1, 1)
            :: repeat (1, 2) (beta - 1)) 1)).
  { rewrite NUM72h.
    apply (sTUP [145941053091; 22294047517; 11347936802; 5868482479; 3006963066; 245140838; 31687688; 13880557; 8471662; 1060669; 174239; 104511; 17481; 12514; 2964; 523; 265; 14; 5] 658375001412 904006860901
           (2 * j) 2 ((1, 1) :: repeat (1, 2) (beta - 1)) 1);
      [exact S72h0 | lia]. }
  apply (hsteps_trans _ (HB [145941053091; 22294047517; 11347936802; 5868482479; 3006963066; 245140838; 31687688; 13880557; 8471662; 1060669; 174239; 104511; 17481; 12514; 2964; 523; 265; 14; 5]
    658375001411 1 904006860900 ((2, 2) :: (2 * j - 2, 2) :: (1, 1)
            :: repeat (1, 2) (beta - 1)) 1)).
  { rewrite NUM72a. rewrite NUM72b.
    apply (hGRIND_even 452003430448 [145941053091; 22294047517; 11347936802; 5868482479; 3006963066; 245140838; 31687688; 13880557; 8471662; 1060669; 174239; 104511; 17481; 12514; 2964; 523; 265; 14; 5]
           658375001411 ((2 * j - 2, 2) :: (1, 1)
           :: repeat (1, 2) (beta - 1)) 1);
      [exact S72g1 | exact S72g2]. }
  apply (hsteps_trans _ (HC [658375001412; 145941053091; 22294047517; 11347936802; 5868482479; 3006963066; 245140838; 31687688; 13880557; 8471662; 1060669; 174239; 104511; 17481; 12514; 2964; 523; 265; 14; 5] 904006860900 1 2 ((2 * j - 4, 2) :: (1, 1)
            :: repeat (1, 2) (beta - 1)) 1)).
  { rewrite NUM72i'. rewrite NUM72b.
    assert (E : ((2 * j - 2 - 2, 2) :: (1, 1)
              :: repeat (1, 2) (beta - 1))
              = ((2 * j - 4, 2) :: (1, 1) :: repeat (1, 2) (beta - 1)))
      by sec_eq.
    rewrite <- E.
    apply (sTUP2_1 [145941053091; 22294047517; 11347936802; 5868482479; 3006963066; 245140838; 31687688; 13880557; 8471662; 1060669; 174239; 104511; 17481; 12514; 2964; 523; 265; 14; 5] 658375001411
           904006860899 (2 * j - 2) ((1, 1) :: repeat (1, 2) (beta - 1))
           1); lia. }
  apply (hsteps_trans _ (HB [658375001412; 145941053091; 22294047517; 11347936802; 5868482479; 3006963066; 245140838; 31687688; 13880557; 8471662; 1060669; 174239; 104511; 17481; 12514; 2964; 523; 265; 14; 5] 904006860900 1 4 ((2 * j - 4, 2) :: (1, 1)
            :: repeat (1, 2) (beta - 1)) 1)).
  { apply (sTDN [658375001412; 145941053091; 22294047517; 11347936802; 5868482479; 3006963066; 245140838; 31687688; 13880557; 8471662; 1060669; 174239; 104511; 17481; 12514; 2964; 523; 265; 14; 5] 904006860900
           ((2 * j - 4, 2) :: (1, 1) :: repeat (1, 2) (beta - 1))
           1). }
  apply (hsteps_trans _ (HC [658375001412; 145941053091; 22294047517; 11347936802; 5868482479; 3006963066; 245140838; 31687688; 13880557; 8471662; 1060669; 174239; 104511; 17481; 12514; 2964; 523; 265; 14; 5] 904006860900 3 2 ((2 * j - 6, 2) :: (1, 1)
            :: repeat (1, 2) (beta - 1)) 1)).
  { assert (E : ((2 * j - 4 - 2, 2) :: (1, 1)
              :: repeat (1, 2) (beta - 1))
              = ((2 * j - 6, 2) :: (1, 1) :: repeat (1, 2) (beta - 1)))
      by sec_eq.
    rewrite <- E.
    apply (sTUP [658375001412; 145941053091; 22294047517; 11347936802; 5868482479; 3006963066; 245140838; 31687688; 13880557; 8471662; 1060669; 174239; 104511; 17481; 12514; 2964; 523; 265; 14; 5] 904006860900
           4 (2 * j - 4) 2 ((1, 1) :: repeat (1, 2) (beta - 1)) 1);
      lia. }
  apply (hsteps_trans _ (HB [658375001412; 145941053091; 22294047517; 11347936802; 5868482479; 3006963066; 245140838; 31687688; 13880557; 8471662; 1060669; 174239; 104511; 17481; 12514; 2964; 523; 265; 14; 5] 904006860900 1 (2 * j - 2)
    ((2, 2) :: (1, 1) :: repeat (1, 2) (beta - 1)) 1)).
  { replace (2 * j - 6) with (2 * (j - 4) + 2) by lia.
    replace (2 * j - 2) with (2 * (j - 4) + 6) by lia.
    apply (CLEANG_even (j - 4) [658375001412; 145941053091; 22294047517; 11347936802; 5868482479; 3006963066; 245140838; 31687688; 13880557; 8471662; 1060669; 174239; 104511; 17481; 12514; 2964; 523; 265; 14; 5] 904006860900 ((1, 1) :: repeat (1, 2) (beta - 1))
           1).
    (* the floor (j - 4) + 1 <= SH26 - 1: route via j <= (SH26 + 2) *)
    apply Nat.le_trans with (j - 3).
    - lia.
    - rewrite NUM72k.
      apply Nat.sub_le_mono_r. exact Hj2. }
  apply (hsteps_trans _ (HB [904006860901; 658375001412; 145941053091; 22294047517; 11347936802; 5868482479; 3006963066; 245140838; 31687688; 13880557; 8471662; 1060669; 174239; 104511; 17481; 12514; 2964; 523; 265; 14; 5] (2 * j - 1) 1 3 (repeat (1, 2) (beta - 1)) 1)).
  { replace (2 * j - 2) with (S (2 * j - 3)) by lia.
    replace (2 * j - 1) with (S (S (2 * j - 3))) by lia.
    rewrite NUM72e'.
    apply (sTRANS2_1 [658375001412; 145941053091; 22294047517; 11347936802; 5868482479; 3006963066; 245140838; 31687688; 13880557; 8471662; 1060669; 174239; 104511; 17481; 12514; 2964; 523; 265; 14; 5]
           904006860900 (2 * j - 3) 1 (repeat (1, 2) (beta - 1)) 1); lia. }
  replace (2 * j + beta - 2) with (2 * j - 1 + (beta - 1)) by lia.
  apply (CASCADE_POPFIN [904006860901; 658375001412; 145941053091; 22294047517; 11347936802; 5868482479; 3006963066; 245140838; 31687688; 13880557; 8471662; 1060669; 174239; 104511; 17481; 12514; 2964; 523; 265; 14; 5] (2 * j - 1) beta); lia.
Qed.

(* ----------------------------------------------------------------- *)
(* TAIL2_END27: the strictly smaller residual core -- the totality  *)
(* of the TOP26 state for r26 = 2 * j, j >= 904006860904                *)
(* (r26 >= 1808013721806), where the GRIND26 pair (r26 - 6, 2) at       *)
(* counter 904006860900 takes the DIPDESC boundary a twenty-seventh       *)
(* time.  A Definition (lemma parameter), never an axiom.          *)
(* ----------------------------------------------------------------- *)

Definition TAIL2_END27 : Prop :=
  forall j beta, 904006860904 <= j -> 2 <= beta ->
  exists pb A, beta <= A /\
    hsteps (HB [145941053091; 22294047517; 11347936802; 5868482479; 3006963066; 245140838; 31687688; 13880557; 8471662; 1060669; 174239; 104511; 17481; 12514; 2964; 523; 265; 14; 5] 658375001412 1 904006860901
              ((2 * j, 2) :: (1, 1) :: repeat (1, 2) (beta - 1)) 1)
           (HB pb A 1 (2 * beta + 1) [] 1).

(* ----------------------------------------------------------------- *)
(* TAIL2_END26_of72: TAIL2_END26, modulo TAIL2_END27.  The j-range *)
(* splits at r26 = 2 * (j - 448515424901): the three small cases           *)
(* and band 26 are proved above; j - 448515424901 >= 904006860904 is the       *)
(* core.                                                            *)
(* ----------------------------------------------------------------- *)

Lemma TAIL2_END26_of72 : TAIL2_END27 -> TAIL2_END26.
Proof.
  intros H25 j beta Hj Hb.
  pose proof (TOP72_TO_TOP26 j beta Hj Hb) as Htop.
  destruct (le_lt_dec 904006860904 (j - 448515424901)) as [Hbig | Hsmall].
  - (* j26 = j - 448515424901 >= 904006860904: the core *)
    destruct (H25 (j - 448515424901) beta Hbig Hb)
      as [pb [A [Ha Hsteps]]].
    exists pb, A. split; [exact Ha |].
    exact (hsteps_trans _ _ _ Htop Hsteps).
  - destruct (le_lt_dec 4 (j - 448515424901)) as [Hband | Htiny].
    + (* band 26: j26 = j - 448515424901, 4 <= j26 <= (SH26 + 2) *)
      exists [904006860901; 658375001412; 145941053091; 22294047517; 11347936802; 5868482479; 3006963066; 245140838; 31687688; 13880557; 8471662; 1060669; 174239; 104511; 17481; 12514; 2964; 523; 265; 14; 5],
        (2 * (j - 448515424901) + beta - 2).
      split; [lia |].
      assert (Hj2 : j - 448515424901 <= (904006860901 + 2)).
      { rewrite NUM72m in Hsmall.
        apply (proj1 (Nat.lt_succ_r _ _) Hsmall). }
      exact (hsteps_trans _ _ _ Htop
               (TOP72_BAND (j - 448515424901) beta Hband Hj2 Hb)).
    + (* tiny: j26 = j - 448515424901 <= 3; j26 >= 1 since 448515424902 <= j *)
      destruct (Nat.eq_dec (j - 448515424901) 1) as [He | Hne].
      * (* r26 = 2 *)
        rewrite He in Htop.
        exists [658375001413; 145941053091; 22294047517; 11347936802; 5868482479; 3006963066; 245140838; 31687688; 13880557; 8471662; 1060669; 174239; 104511; 17481; 12514; 2964; 523; 265; 14; 5],
          (904006860902 + (beta - 1)).
        split; [rewrite NUM72n; lia |].
        exact (hsteps_trans _ _ _ Htop (TOP72_2 beta Hb)).
      * destruct (Nat.eq_dec (j - 448515424901) 2) as [He | Hne'].
        -- (* r26 = 4 *)
           rewrite He in Htop.
           exists [904006860901; 658375001412; 145941053091; 22294047517; 11347936802; 5868482479; 3006963066; 245140838; 31687688; 13880557; 8471662; 1060669; 174239; 104511; 17481; 12514; 2964; 523; 265; 14; 5], (beta + 2).
           split; [lia |].
           exact (hsteps_trans _ _ _ Htop (TOP72_4 beta Hb)).
        -- destruct (Nat.eq_dec (j - 448515424901) 3) as [He | Hne''].
           ++ (* r26 = 6 *)
              rewrite He in Htop.
              exists [904006860901; 658375001412; 145941053091; 22294047517; 11347936802; 5868482479; 3006963066; 245140838; 31687688; 13880557; 8471662; 1060669; 174239; 104511; 17481; 12514; 2964; 523; 265; 14; 5], (beta + 4).
              split; [lia |].
              exact (hsteps_trans _ _ _ Htop (TOP72_6 beta Hb)).
           ++ (* j26 = 0, contradicting 448515424902 <= j *)
              exfalso.
              assert (H0 : j - 448515424901 = 0) by lia.
              rewrite NUM72m2 in Hj.
              lia.
Qed.

(* ----------------------------------------------------------------- *)
(* ESC_ERA_LAW_72: the phase-8 ESC era law at every even            *)
(* R >= 1278 (M >= 616), modulo TAIL2_END27 alone.                  *)
(* ----------------------------------------------------------------- *)

Lemma ESC_ERA_LAW_72 : TAIL2_END27 ->
  forall M beta, 616 <= M -> 2 <= beta ->
  exists n c pb a,
    run n (esc_src (2 * M + 52) (beta - 2)) = Some c
    /\ cfg_sim c (rcsec (false :: repeat true (S a) ++ enc pb)
                        (2 * beta + 2) [(1, 2)])
    /\ beta <= a.
Proof.
  intros H M beta HM Hb.
  apply (ESC_ERA_LAW_71 (TAIL2_END26_of72 H) M beta HM Hb).
Qed.

(* ----------------------------------------------------------------- *)
(* Assumption audit                                                  *)
(* ----------------------------------------------------------------- *)
Print Assumptions TOP72_BAND.
Print Assumptions TAIL2_END26_of72.
Print Assumptions ESC_ERA_LAW_72.
