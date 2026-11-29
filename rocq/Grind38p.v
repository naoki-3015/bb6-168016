(* ================================================================= *)
(* Phase 70 (tail): the TOP24 closings, the residual core          *)
(* TAIL2_END25, TAIL2_END24_of70 and ESC_ERA_LAW_70.  Mirrors      *)
(* Grind37p.v at the TOP24 constants.                              *)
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
               Grind37a Grind37ab Grind37h Grind37l Grind37m Grind37n
               Grind37o Grind37p
               Grind38a Grind38ab Grind38h Grind38l Grind38m Grind38n
               Grind38o.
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

Lemma TOP70_BAND : forall j beta, 4 <= j -> j <= (224257712447 + 2) -> 2 <= beta ->
  hsteps (HB [26232447061; 3052983444; 1181183951; 735811771; 83962875; 42618613; 20005395; 11093051; 2675963; 1361450; 131450; 43587; 24413; 5311; 2881; 1065; 556; 50; 14; 5] 149972557538 1 224257712447
            ((2 * j, 2) :: (1, 1) :: repeat (1, 2) (beta - 1)) 1)
         (HB [224257712447; 149972557538; 26232447061; 3052983444; 1181183951; 735811771; 83962875; 42618613; 20005395; 11093051; 2675963; 1361450; 131450; 43587; 24413; 5311; 2881; 1065; 556; 50; 14; 5]
            (2 * j + beta - 2) 1 (2 * beta + 1) [] 1).
Proof.
  intros j beta Hj1 Hj2 Hb.
  apply (hsteps_trans _ (HC [26232447061; 3052983444; 1181183951; 735811771; 83962875; 42618613; 20005395; 11093051; 2675963; 1361450; 131450; 43587; 24413; 5311; 2881; 1065; 556; 50; 14; 5]
    149972557538 224257712446 2 ((2 * j - 2, 2) :: (1, 1)
            :: repeat (1, 2) (beta - 1)) 1)).
  { rewrite NUM70h.
    apply (sTUP [26232447061; 3052983444; 1181183951; 735811771; 83962875; 42618613; 20005395; 11093051; 2675963; 1361450; 131450; 43587; 24413; 5311; 2881; 1065; 556; 50; 14; 5] 149972557538 224257712447
           (2 * j) 2 ((1, 1) :: repeat (1, 2) (beta - 1)) 1);
      [exact S70h0 | lia]. }
  apply (hsteps_trans _ (HB [26232447061; 3052983444; 1181183951; 735811771; 83962875; 42618613; 20005395; 11093051; 2675963; 1361450; 131450; 43587; 24413; 5311; 2881; 1065; 556; 50; 14; 5]
    149972557537 1 224257712446 ((2, 2) :: (2 * j - 2, 2) :: (1, 1)
            :: repeat (1, 2) (beta - 1)) 1)).
  { rewrite NUM70a. rewrite NUM70b.
    apply (hGRIND_even 112128856221 [26232447061; 3052983444; 1181183951; 735811771; 83962875; 42618613; 20005395; 11093051; 2675963; 1361450; 131450; 43587; 24413; 5311; 2881; 1065; 556; 50; 14; 5]
           149972557537 ((2 * j - 2, 2) :: (1, 1)
           :: repeat (1, 2) (beta - 1)) 1);
      [exact S70g1 | exact S70g2]. }
  apply (hsteps_trans _ (HC [149972557538; 26232447061; 3052983444; 1181183951; 735811771; 83962875; 42618613; 20005395; 11093051; 2675963; 1361450; 131450; 43587; 24413; 5311; 2881; 1065; 556; 50; 14; 5] 224257712446 1 2 ((2 * j - 4, 2) :: (1, 1)
            :: repeat (1, 2) (beta - 1)) 1)).
  { rewrite NUM70i'. rewrite NUM70b.
    assert (E : ((2 * j - 2 - 2, 2) :: (1, 1)
              :: repeat (1, 2) (beta - 1))
              = ((2 * j - 4, 2) :: (1, 1) :: repeat (1, 2) (beta - 1)))
      by sec_eq.
    rewrite <- E.
    apply (sTUP2_1 [26232447061; 3052983444; 1181183951; 735811771; 83962875; 42618613; 20005395; 11093051; 2675963; 1361450; 131450; 43587; 24413; 5311; 2881; 1065; 556; 50; 14; 5] 149972557537
           224257712445 (2 * j - 2) ((1, 1) :: repeat (1, 2) (beta - 1))
           1); lia. }
  apply (hsteps_trans _ (HB [149972557538; 26232447061; 3052983444; 1181183951; 735811771; 83962875; 42618613; 20005395; 11093051; 2675963; 1361450; 131450; 43587; 24413; 5311; 2881; 1065; 556; 50; 14; 5] 224257712446 1 4 ((2 * j - 4, 2) :: (1, 1)
            :: repeat (1, 2) (beta - 1)) 1)).
  { apply (sTDN [149972557538; 26232447061; 3052983444; 1181183951; 735811771; 83962875; 42618613; 20005395; 11093051; 2675963; 1361450; 131450; 43587; 24413; 5311; 2881; 1065; 556; 50; 14; 5] 224257712446
           ((2 * j - 4, 2) :: (1, 1) :: repeat (1, 2) (beta - 1))
           1). }
  apply (hsteps_trans _ (HC [149972557538; 26232447061; 3052983444; 1181183951; 735811771; 83962875; 42618613; 20005395; 11093051; 2675963; 1361450; 131450; 43587; 24413; 5311; 2881; 1065; 556; 50; 14; 5] 224257712446 3 2 ((2 * j - 6, 2) :: (1, 1)
            :: repeat (1, 2) (beta - 1)) 1)).
  { assert (E : ((2 * j - 4 - 2, 2) :: (1, 1)
              :: repeat (1, 2) (beta - 1))
              = ((2 * j - 6, 2) :: (1, 1) :: repeat (1, 2) (beta - 1)))
      by sec_eq.
    rewrite <- E.
    apply (sTUP [149972557538; 26232447061; 3052983444; 1181183951; 735811771; 83962875; 42618613; 20005395; 11093051; 2675963; 1361450; 131450; 43587; 24413; 5311; 2881; 1065; 556; 50; 14; 5] 224257712446
           4 (2 * j - 4) 2 ((1, 1) :: repeat (1, 2) (beta - 1)) 1);
      lia. }
  apply (hsteps_trans _ (HB [149972557538; 26232447061; 3052983444; 1181183951; 735811771; 83962875; 42618613; 20005395; 11093051; 2675963; 1361450; 131450; 43587; 24413; 5311; 2881; 1065; 556; 50; 14; 5] 224257712446 1 (2 * j - 2)
    ((2, 2) :: (1, 1) :: repeat (1, 2) (beta - 1)) 1)).
  { replace (2 * j - 6) with (2 * (j - 4) + 2) by lia.
    replace (2 * j - 2) with (2 * (j - 4) + 6) by lia.
    apply (CLEANG_even (j - 4) [149972557538; 26232447061; 3052983444; 1181183951; 735811771; 83962875; 42618613; 20005395; 11093051; 2675963; 1361450; 131450; 43587; 24413; 5311; 2881; 1065; 556; 50; 14; 5] 224257712446 ((1, 1) :: repeat (1, 2) (beta - 1))
           1).
    (* the floor (j - 4) + 1 <= SH24 - 1: route via j <= (SH24 + 2) *)
    apply Nat.le_trans with (j - 3).
    - lia.
    - rewrite NUM70k.
      apply Nat.sub_le_mono_r. exact Hj2. }
  apply (hsteps_trans _ (HB [224257712447; 149972557538; 26232447061; 3052983444; 1181183951; 735811771; 83962875; 42618613; 20005395; 11093051; 2675963; 1361450; 131450; 43587; 24413; 5311; 2881; 1065; 556; 50; 14; 5] (2 * j - 1) 1 3 (repeat (1, 2) (beta - 1)) 1)).
  { replace (2 * j - 2) with (S (2 * j - 3)) by lia.
    replace (2 * j - 1) with (S (S (2 * j - 3))) by lia.
    rewrite NUM70e'.
    apply (sTRANS2_1 [149972557538; 26232447061; 3052983444; 1181183951; 735811771; 83962875; 42618613; 20005395; 11093051; 2675963; 1361450; 131450; 43587; 24413; 5311; 2881; 1065; 556; 50; 14; 5]
           224257712446 (2 * j - 3) 1 (repeat (1, 2) (beta - 1)) 1); lia. }
  replace (2 * j + beta - 2) with (2 * j - 1 + (beta - 1)) by lia.
  apply (CASCADE_POPFIN [224257712447; 149972557538; 26232447061; 3052983444; 1181183951; 735811771; 83962875; 42618613; 20005395; 11093051; 2675963; 1361450; 131450; 43587; 24413; 5311; 2881; 1065; 556; 50; 14; 5] (2 * j - 1) beta); lia.
Qed.

(* ----------------------------------------------------------------- *)
(* TAIL2_END25: the strictly smaller residual core -- the totality  *)
(* of the TOP24 state for r24 = 2 * j, j >= 224257712450                *)
(* (r24 >= 448515424898), where the GRIND24 pair (r24 - 6, 2) at       *)
(* counter 224257712446 takes the DIPDESC boundary a twenty-fifth       *)
(* time.  A Definition (lemma parameter), never an axiom.          *)
(* ----------------------------------------------------------------- *)

Definition TAIL2_END25 : Prop :=
  forall j beta, 224257712450 <= j -> 2 <= beta ->
  exists pb A, beta <= A /\
    hsteps (HB [26232447061; 3052983444; 1181183951; 735811771; 83962875; 42618613; 20005395; 11093051; 2675963; 1361450; 131450; 43587; 24413; 5311; 2881; 1065; 556; 50; 14; 5] 149972557538 1 224257712447
              ((2 * j, 2) :: (1, 1) :: repeat (1, 2) (beta - 1)) 1)
           (HB pb A 1 (2 * beta + 1) [] 1).

(* ----------------------------------------------------------------- *)
(* TAIL2_END24_of70: TAIL2_END24, modulo TAIL2_END25.  The j-range *)
(* splits at r24 = 2 * (j - 105259407757): the three small cases           *)
(* and band 24 are proved above; j - 105259407757 >= 224257712450 is the       *)
(* core.                                                            *)
(* ----------------------------------------------------------------- *)

Lemma TAIL2_END24_of70 : TAIL2_END25 -> TAIL2_END24.
Proof.
  intros H23 j beta Hj Hb.
  pose proof (TOP70_TO_TOP24 j beta Hj Hb) as Htop.
  destruct (le_lt_dec 224257712450 (j - 105259407757)) as [Hbig | Hsmall].
  - (* j24 = j - 105259407757 >= 224257712450: the core *)
    destruct (H23 (j - 105259407757) beta Hbig Hb)
      as [pb [A [Ha Hsteps]]].
    exists pb, A. split; [exact Ha |].
    exact (hsteps_trans _ _ _ Htop Hsteps).
  - destruct (le_lt_dec 4 (j - 105259407757)) as [Hband | Htiny].
    + (* band 24: j24 = j - 105259407757, 4 <= j24 <= (SH24 + 2) *)
      exists [224257712447; 149972557538; 26232447061; 3052983444; 1181183951; 735811771; 83962875; 42618613; 20005395; 11093051; 2675963; 1361450; 131450; 43587; 24413; 5311; 2881; 1065; 556; 50; 14; 5],
        (2 * (j - 105259407757) + beta - 2).
      split; [lia |].
      assert (Hj2 : j - 105259407757 <= (224257712447 + 2)).
      { rewrite NUM70m in Hsmall.
        apply (proj1 (Nat.lt_succ_r _ _) Hsmall). }
      exact (hsteps_trans _ _ _ Htop
               (TOP70_BAND (j - 105259407757) beta Hband Hj2 Hb)).
    + (* tiny: j24 = j - 105259407757 <= 3; j24 >= 1 since 105259407758 <= j *)
      destruct (Nat.eq_dec (j - 105259407757) 1) as [He | Hne].
      * (* r24 = 2 *)
        rewrite He in Htop.
        exists [149972557539; 26232447061; 3052983444; 1181183951; 735811771; 83962875; 42618613; 20005395; 11093051; 2675963; 1361450; 131450; 43587; 24413; 5311; 2881; 1065; 556; 50; 14; 5],
          (224257712448 + (beta - 1)).
        split; [rewrite NUM70n; lia |].
        exact (hsteps_trans _ _ _ Htop (TOP70_2 beta Hb)).
      * destruct (Nat.eq_dec (j - 105259407757) 2) as [He | Hne'].
        -- (* r24 = 4 *)
           rewrite He in Htop.
           exists [224257712447; 149972557538; 26232447061; 3052983444; 1181183951; 735811771; 83962875; 42618613; 20005395; 11093051; 2675963; 1361450; 131450; 43587; 24413; 5311; 2881; 1065; 556; 50; 14; 5], (beta + 2).
           split; [lia |].
           exact (hsteps_trans _ _ _ Htop (TOP70_4 beta Hb)).
        -- destruct (Nat.eq_dec (j - 105259407757) 3) as [He | Hne''].
           ++ (* r24 = 6 *)
              rewrite He in Htop.
              exists [224257712447; 149972557538; 26232447061; 3052983444; 1181183951; 735811771; 83962875; 42618613; 20005395; 11093051; 2675963; 1361450; 131450; 43587; 24413; 5311; 2881; 1065; 556; 50; 14; 5], (beta + 4).
              split; [lia |].
              exact (hsteps_trans _ _ _ Htop (TOP70_6 beta Hb)).
           ++ (* j24 = 0, contradicting 105259407758 <= j *)
              exfalso.
              assert (H0 : j - 105259407757 = 0) by lia.
              rewrite NUM70m2 in Hj.
              lia.
Qed.

(* ----------------------------------------------------------------- *)
(* ESC_ERA_LAW_70: the phase-8 ESC era law at every even            *)
(* R >= 1278 (M >= 616), modulo TAIL2_END25 alone.                  *)
(* ----------------------------------------------------------------- *)

Lemma ESC_ERA_LAW_70 : TAIL2_END25 ->
  forall M beta, 616 <= M -> 2 <= beta ->
  exists n c pb a,
    run n (esc_src (2 * M + 52) (beta - 2)) = Some c
    /\ cfg_sim c (rcsec (false :: repeat true (S a) ++ enc pb)
                        (2 * beta + 2) [(1, 2)])
    /\ beta <= a.
Proof.
  intros H M beta HM Hb.
  apply (ESC_ERA_LAW_69 (TAIL2_END24_of70 H) M beta HM Hb).
Qed.

(* ----------------------------------------------------------------- *)
(* Assumption audit                                                  *)
(* ----------------------------------------------------------------- *)
Print Assumptions TOP70_BAND.
Print Assumptions TAIL2_END24_of70.
Print Assumptions ESC_ERA_LAW_70.
