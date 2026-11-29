(* ================================================================= *)
(* Phase 69 (tail): the TOP23 closings, the residual core          *)
(* TAIL2_END24, TAIL2_END23_of69 and ESC_ERA_LAW_69.  Mirrors      *)
(* Grind36p.v at the TOP23 constants.                              *)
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
               Grind36a Grind36ab Grind36h Grind36l Grind36m Grind36n
               Grind36o Grind36p
               Grind37a Grind37ab Grind37h Grind37l Grind37m Grind37n
               Grind37o.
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

Lemma TOP69_BAND : forall j beta, 4 <= j -> j <= (105259407755 + 2) -> 2 <= beta ->
  hsteps (HB [20232815075; 10247151613; 2999815991; 1774085758; 269867176; 50857619; 31286212; 4825395; 735859; 399391; 20959; 10624; 211; 111; 35; 20; 0] 54204527085 1 105259407755
            ((2 * j, 2) :: (1, 1) :: repeat (1, 2) (beta - 1)) 1)
         (HB [105259407755; 54204527085; 20232815075; 10247151613; 2999815991; 1774085758; 269867176; 50857619; 31286212; 4825395; 735859; 399391; 20959; 10624; 211; 111; 35; 20; 0]
            (2 * j + beta - 2) 1 (2 * beta + 1) [] 1).
Proof.
  intros j beta Hj1 Hj2 Hb.
  apply (hsteps_trans _ (HC [20232815075; 10247151613; 2999815991; 1774085758; 269867176; 50857619; 31286212; 4825395; 735859; 399391; 20959; 10624; 211; 111; 35; 20; 0]
    54204527085 105259407754 2 ((2 * j - 2, 2) :: (1, 1)
            :: repeat (1, 2) (beta - 1)) 1)).
  { rewrite NUM69h.
    apply (sTUP [20232815075; 10247151613; 2999815991; 1774085758; 269867176; 50857619; 31286212; 4825395; 735859; 399391; 20959; 10624; 211; 111; 35; 20; 0] 54204527085 105259407755
           (2 * j) 2 ((1, 1) :: repeat (1, 2) (beta - 1)) 1);
      [exact S69h0 | lia]. }
  apply (hsteps_trans _ (HB [20232815075; 10247151613; 2999815991; 1774085758; 269867176; 50857619; 31286212; 4825395; 735859; 399391; 20959; 10624; 211; 111; 35; 20; 0]
    54204527084 1 105259407754 ((2, 2) :: (2 * j - 2, 2) :: (1, 1)
            :: repeat (1, 2) (beta - 1)) 1)).
  { rewrite NUM69a. rewrite NUM69b.
    apply (hGRIND_even 52629703875 [20232815075; 10247151613; 2999815991; 1774085758; 269867176; 50857619; 31286212; 4825395; 735859; 399391; 20959; 10624; 211; 111; 35; 20; 0]
           54204527084 ((2 * j - 2, 2) :: (1, 1)
           :: repeat (1, 2) (beta - 1)) 1);
      [exact S69g1 | exact S69g2]. }
  apply (hsteps_trans _ (HC [54204527085; 20232815075; 10247151613; 2999815991; 1774085758; 269867176; 50857619; 31286212; 4825395; 735859; 399391; 20959; 10624; 211; 111; 35; 20; 0] 105259407754 1 2 ((2 * j - 4, 2) :: (1, 1)
            :: repeat (1, 2) (beta - 1)) 1)).
  { rewrite NUM69i'. rewrite NUM69b.
    assert (E : ((2 * j - 2 - 2, 2) :: (1, 1)
              :: repeat (1, 2) (beta - 1))
              = ((2 * j - 4, 2) :: (1, 1) :: repeat (1, 2) (beta - 1)))
      by sec_eq.
    rewrite <- E.
    apply (sTUP2_1 [20232815075; 10247151613; 2999815991; 1774085758; 269867176; 50857619; 31286212; 4825395; 735859; 399391; 20959; 10624; 211; 111; 35; 20; 0] 54204527084
           105259407753 (2 * j - 2) ((1, 1) :: repeat (1, 2) (beta - 1))
           1); lia. }
  apply (hsteps_trans _ (HB [54204527085; 20232815075; 10247151613; 2999815991; 1774085758; 269867176; 50857619; 31286212; 4825395; 735859; 399391; 20959; 10624; 211; 111; 35; 20; 0] 105259407754 1 4 ((2 * j - 4, 2) :: (1, 1)
            :: repeat (1, 2) (beta - 1)) 1)).
  { apply (sTDN [54204527085; 20232815075; 10247151613; 2999815991; 1774085758; 269867176; 50857619; 31286212; 4825395; 735859; 399391; 20959; 10624; 211; 111; 35; 20; 0] 105259407754
           ((2 * j - 4, 2) :: (1, 1) :: repeat (1, 2) (beta - 1))
           1). }
  apply (hsteps_trans _ (HC [54204527085; 20232815075; 10247151613; 2999815991; 1774085758; 269867176; 50857619; 31286212; 4825395; 735859; 399391; 20959; 10624; 211; 111; 35; 20; 0] 105259407754 3 2 ((2 * j - 6, 2) :: (1, 1)
            :: repeat (1, 2) (beta - 1)) 1)).
  { assert (E : ((2 * j - 4 - 2, 2) :: (1, 1)
              :: repeat (1, 2) (beta - 1))
              = ((2 * j - 6, 2) :: (1, 1) :: repeat (1, 2) (beta - 1)))
      by sec_eq.
    rewrite <- E.
    apply (sTUP [54204527085; 20232815075; 10247151613; 2999815991; 1774085758; 269867176; 50857619; 31286212; 4825395; 735859; 399391; 20959; 10624; 211; 111; 35; 20; 0] 105259407754
           4 (2 * j - 4) 2 ((1, 1) :: repeat (1, 2) (beta - 1)) 1);
      lia. }
  apply (hsteps_trans _ (HB [54204527085; 20232815075; 10247151613; 2999815991; 1774085758; 269867176; 50857619; 31286212; 4825395; 735859; 399391; 20959; 10624; 211; 111; 35; 20; 0] 105259407754 1 (2 * j - 2)
    ((2, 2) :: (1, 1) :: repeat (1, 2) (beta - 1)) 1)).
  { replace (2 * j - 6) with (2 * (j - 4) + 2) by lia.
    replace (2 * j - 2) with (2 * (j - 4) + 6) by lia.
    apply (CLEANG_even (j - 4) [54204527085; 20232815075; 10247151613; 2999815991; 1774085758; 269867176; 50857619; 31286212; 4825395; 735859; 399391; 20959; 10624; 211; 111; 35; 20; 0] 105259407754 ((1, 1) :: repeat (1, 2) (beta - 1))
           1).
    (* the floor (j - 4) + 1 <= SH23 - 1: route via j <= (SH23 + 2) *)
    apply Nat.le_trans with (j - 3).
    - lia.
    - rewrite NUM69k.
      apply Nat.sub_le_mono_r. exact Hj2. }
  apply (hsteps_trans _ (HB [105259407755; 54204527085; 20232815075; 10247151613; 2999815991; 1774085758; 269867176; 50857619; 31286212; 4825395; 735859; 399391; 20959; 10624; 211; 111; 35; 20; 0] (2 * j - 1) 1 3 (repeat (1, 2) (beta - 1)) 1)).
  { replace (2 * j - 2) with (S (2 * j - 3)) by lia.
    replace (2 * j - 1) with (S (S (2 * j - 3))) by lia.
    rewrite NUM69e'.
    apply (sTRANS2_1 [54204527085; 20232815075; 10247151613; 2999815991; 1774085758; 269867176; 50857619; 31286212; 4825395; 735859; 399391; 20959; 10624; 211; 111; 35; 20; 0]
           105259407754 (2 * j - 3) 1 (repeat (1, 2) (beta - 1)) 1); lia. }
  replace (2 * j + beta - 2) with (2 * j - 1 + (beta - 1)) by lia.
  apply (CASCADE_POPFIN [105259407755; 54204527085; 20232815075; 10247151613; 2999815991; 1774085758; 269867176; 50857619; 31286212; 4825395; 735859; 399391; 20959; 10624; 211; 111; 35; 20; 0] (2 * j - 1) beta); lia.
Qed.

(* ----------------------------------------------------------------- *)
(* TAIL2_END24: the strictly smaller residual core -- the totality  *)
(* of the TOP23 state for r23 = 2 * j, j >= 105259407758                *)
(* (r23 >= 210518815514), where the GRIND23 pair (r23 - 6, 2) at       *)
(* counter 105259407754 takes the DIPDESC boundary a twenty-fourth       *)
(* time.  A Definition (lemma parameter), never an axiom.          *)
(* ----------------------------------------------------------------- *)

Definition TAIL2_END24 : Prop :=
  forall j beta, 105259407758 <= j -> 2 <= beta ->
  exists pb A, beta <= A /\
    hsteps (HB [20232815075; 10247151613; 2999815991; 1774085758; 269867176; 50857619; 31286212; 4825395; 735859; 399391; 20959; 10624; 211; 111; 35; 20; 0] 54204527085 1 105259407755
              ((2 * j, 2) :: (1, 1) :: repeat (1, 2) (beta - 1)) 1)
           (HB pb A 1 (2 * beta + 1) [] 1).

(* ----------------------------------------------------------------- *)
(* TAIL2_END23_of69: TAIL2_END23, modulo TAIL2_END24.  The j-range *)
(* splits at r23 = 2 * (j - 52629703877): the three small cases           *)
(* and band 23 are proved above; j - 52629703877 >= 105259407758 is the       *)
(* core.                                                            *)
(* ----------------------------------------------------------------- *)

Lemma TAIL2_END23_of69 : TAIL2_END24 -> TAIL2_END23.
Proof.
  intros H22 j beta Hj Hb.
  pose proof (TOP69_TO_TOP23 j beta Hj Hb) as Htop.
  destruct (le_lt_dec 105259407758 (j - 52629703877)) as [Hbig | Hsmall].
  - (* j23 = j - 52629703877 >= 105259407758: the core *)
    destruct (H22 (j - 52629703877) beta Hbig Hb)
      as [pb [A [Ha Hsteps]]].
    exists pb, A. split; [exact Ha |].
    exact (hsteps_trans _ _ _ Htop Hsteps).
  - destruct (le_lt_dec 4 (j - 52629703877)) as [Hband | Htiny].
    + (* band 23: j23 = j - 52629703877, 4 <= j23 <= (SH23 + 2) *)
      exists [105259407755; 54204527085; 20232815075; 10247151613; 2999815991; 1774085758; 269867176; 50857619; 31286212; 4825395; 735859; 399391; 20959; 10624; 211; 111; 35; 20; 0],
        (2 * (j - 52629703877) + beta - 2).
      split; [lia |].
      assert (Hj2 : j - 52629703877 <= (105259407755 + 2)).
      { rewrite NUM69m in Hsmall.
        apply (proj1 (Nat.lt_succ_r _ _) Hsmall). }
      exact (hsteps_trans _ _ _ Htop
               (TOP69_BAND (j - 52629703877) beta Hband Hj2 Hb)).
    + (* tiny: j23 = j - 52629703877 <= 3; j23 >= 1 since 52629703878 <= j *)
      destruct (Nat.eq_dec (j - 52629703877) 1) as [He | Hne].
      * (* r23 = 2 *)
        rewrite He in Htop.
        exists [54204527086; 20232815075; 10247151613; 2999815991; 1774085758; 269867176; 50857619; 31286212; 4825395; 735859; 399391; 20959; 10624; 211; 111; 35; 20; 0],
          (105259407756 + (beta - 1)).
        split; [rewrite NUM69n; lia |].
        exact (hsteps_trans _ _ _ Htop (TOP69_2 beta Hb)).
      * destruct (Nat.eq_dec (j - 52629703877) 2) as [He | Hne'].
        -- (* r23 = 4 *)
           rewrite He in Htop.
           exists [105259407755; 54204527085; 20232815075; 10247151613; 2999815991; 1774085758; 269867176; 50857619; 31286212; 4825395; 735859; 399391; 20959; 10624; 211; 111; 35; 20; 0], (beta + 2).
           split; [lia |].
           exact (hsteps_trans _ _ _ Htop (TOP69_4 beta Hb)).
        -- destruct (Nat.eq_dec (j - 52629703877) 3) as [He | Hne''].
           ++ (* r23 = 6 *)
              rewrite He in Htop.
              exists [105259407755; 54204527085; 20232815075; 10247151613; 2999815991; 1774085758; 269867176; 50857619; 31286212; 4825395; 735859; 399391; 20959; 10624; 211; 111; 35; 20; 0], (beta + 4).
              split; [lia |].
              exact (hsteps_trans _ _ _ Htop (TOP69_6 beta Hb)).
           ++ (* j23 = 0, contradicting 52629703878 <= j *)
              exfalso.
              assert (H0 : j - 52629703877 = 0) by lia.
              rewrite NUM69m2 in Hj.
              lia.
Qed.

(* ----------------------------------------------------------------- *)
(* ESC_ERA_LAW_69: the phase-8 ESC era law at every even            *)
(* R >= 1278 (M >= 616), modulo TAIL2_END24 alone.                  *)
(* ----------------------------------------------------------------- *)

Lemma ESC_ERA_LAW_69 : TAIL2_END24 ->
  forall M beta, 616 <= M -> 2 <= beta ->
  exists n c pb a,
    run n (esc_src (2 * M + 52) (beta - 2)) = Some c
    /\ cfg_sim c (rcsec (false :: repeat true (S a) ++ enc pb)
                        (2 * beta + 2) [(1, 2)])
    /\ beta <= a.
Proof.
  intros H M beta HM Hb.
  apply (ESC_ERA_LAW_68 (TAIL2_END23_of69 H) M beta HM Hb).
Qed.

(* ----------------------------------------------------------------- *)
(* Assumption audit                                                  *)
(* ----------------------------------------------------------------- *)
Print Assumptions TOP69_BAND.
Print Assumptions TAIL2_END23_of69.
Print Assumptions ESC_ERA_LAW_69.
