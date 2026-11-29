(* ================================================================= *)
(* Phase 68 (tail): the TOP22 closings, the residual core          *)
(* TAIL2_END23, TAIL2_END22_of68 and ESC_ERA_LAW_68.  Mirrors      *)
(* Grind35p.v at the TOP22 constants.                              *)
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
               Grind35a Grind35ab Grind35h Grind35l Grind35m Grind35n
               Grind35o Grind35p
               Grind36a Grind36ab Grind36h Grind36l Grind36m Grind36n
               Grind36o.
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

Lemma TOP68_BAND : forall j beta, 4 <= j -> j <= (52629703875 + 2) -> 2 <= beta ->
  hsteps (HB [4658305774; 799795985; 506611408; 65147335; 18363891; 10856905; 1852879; 1143805; 224399; 127988; 12326; 1234; 407; 257; 35; 20; 0] 31124249834 1 52629703875
            ((2 * j, 2) :: (1, 1) :: repeat (1, 2) (beta - 1)) 1)
         (HB [52629703875; 31124249834; 4658305774; 799795985; 506611408; 65147335; 18363891; 10856905; 1852879; 1143805; 224399; 127988; 12326; 1234; 407; 257; 35; 20; 0]
            (2 * j + beta - 2) 1 (2 * beta + 1) [] 1).
Proof.
  intros j beta Hj1 Hj2 Hb.
  apply (hsteps_trans _ (HC [4658305774; 799795985; 506611408; 65147335; 18363891; 10856905; 1852879; 1143805; 224399; 127988; 12326; 1234; 407; 257; 35; 20; 0]
    31124249834 52629703874 2 ((2 * j - 2, 2) :: (1, 1)
            :: repeat (1, 2) (beta - 1)) 1)).
  { rewrite NUM68h.
    apply (sTUP [4658305774; 799795985; 506611408; 65147335; 18363891; 10856905; 1852879; 1143805; 224399; 127988; 12326; 1234; 407; 257; 35; 20; 0] 31124249834 52629703875
           (2 * j) 2 ((1, 1) :: repeat (1, 2) (beta - 1)) 1);
      [exact S68h0 | lia]. }
  apply (hsteps_trans _ (HB [4658305774; 799795985; 506611408; 65147335; 18363891; 10856905; 1852879; 1143805; 224399; 127988; 12326; 1234; 407; 257; 35; 20; 0]
    31124249833 1 52629703874 ((2, 2) :: (2 * j - 2, 2) :: (1, 1)
            :: repeat (1, 2) (beta - 1)) 1)).
  { rewrite NUM68a. rewrite NUM68b.
    apply (hGRIND_even 26314851935 [4658305774; 799795985; 506611408; 65147335; 18363891; 10856905; 1852879; 1143805; 224399; 127988; 12326; 1234; 407; 257; 35; 20; 0]
           31124249833 ((2 * j - 2, 2) :: (1, 1)
           :: repeat (1, 2) (beta - 1)) 1);
      [exact S68g1 | exact S68g2]. }
  apply (hsteps_trans _ (HC [31124249834; 4658305774; 799795985; 506611408; 65147335; 18363891; 10856905; 1852879; 1143805; 224399; 127988; 12326; 1234; 407; 257; 35; 20; 0] 52629703874 1 2 ((2 * j - 4, 2) :: (1, 1)
            :: repeat (1, 2) (beta - 1)) 1)).
  { rewrite NUM68i'. rewrite NUM68b.
    assert (E : ((2 * j - 2 - 2, 2) :: (1, 1)
              :: repeat (1, 2) (beta - 1))
              = ((2 * j - 4, 2) :: (1, 1) :: repeat (1, 2) (beta - 1)))
      by sec_eq.
    rewrite <- E.
    apply (sTUP2_1 [4658305774; 799795985; 506611408; 65147335; 18363891; 10856905; 1852879; 1143805; 224399; 127988; 12326; 1234; 407; 257; 35; 20; 0] 31124249833
           52629703873 (2 * j - 2) ((1, 1) :: repeat (1, 2) (beta - 1))
           1); lia. }
  apply (hsteps_trans _ (HB [31124249834; 4658305774; 799795985; 506611408; 65147335; 18363891; 10856905; 1852879; 1143805; 224399; 127988; 12326; 1234; 407; 257; 35; 20; 0] 52629703874 1 4 ((2 * j - 4, 2) :: (1, 1)
            :: repeat (1, 2) (beta - 1)) 1)).
  { apply (sTDN [31124249834; 4658305774; 799795985; 506611408; 65147335; 18363891; 10856905; 1852879; 1143805; 224399; 127988; 12326; 1234; 407; 257; 35; 20; 0] 52629703874
           ((2 * j - 4, 2) :: (1, 1) :: repeat (1, 2) (beta - 1))
           1). }
  apply (hsteps_trans _ (HC [31124249834; 4658305774; 799795985; 506611408; 65147335; 18363891; 10856905; 1852879; 1143805; 224399; 127988; 12326; 1234; 407; 257; 35; 20; 0] 52629703874 3 2 ((2 * j - 6, 2) :: (1, 1)
            :: repeat (1, 2) (beta - 1)) 1)).
  { assert (E : ((2 * j - 4 - 2, 2) :: (1, 1)
              :: repeat (1, 2) (beta - 1))
              = ((2 * j - 6, 2) :: (1, 1) :: repeat (1, 2) (beta - 1)))
      by sec_eq.
    rewrite <- E.
    apply (sTUP [31124249834; 4658305774; 799795985; 506611408; 65147335; 18363891; 10856905; 1852879; 1143805; 224399; 127988; 12326; 1234; 407; 257; 35; 20; 0] 52629703874
           4 (2 * j - 4) 2 ((1, 1) :: repeat (1, 2) (beta - 1)) 1);
      lia. }
  apply (hsteps_trans _ (HB [31124249834; 4658305774; 799795985; 506611408; 65147335; 18363891; 10856905; 1852879; 1143805; 224399; 127988; 12326; 1234; 407; 257; 35; 20; 0] 52629703874 1 (2 * j - 2)
    ((2, 2) :: (1, 1) :: repeat (1, 2) (beta - 1)) 1)).
  { replace (2 * j - 6) with (2 * (j - 4) + 2) by lia.
    replace (2 * j - 2) with (2 * (j - 4) + 6) by lia.
    apply (CLEANG_even (j - 4) [31124249834; 4658305774; 799795985; 506611408; 65147335; 18363891; 10856905; 1852879; 1143805; 224399; 127988; 12326; 1234; 407; 257; 35; 20; 0] 52629703874 ((1, 1) :: repeat (1, 2) (beta - 1))
           1).
    (* the floor (j - 4) + 1 <= SH21 - 1: route via j <= (SH21 + 2) *)
    apply Nat.le_trans with (j - 3).
    - lia.
    - rewrite NUM68k.
      apply Nat.sub_le_mono_r. exact Hj2. }
  apply (hsteps_trans _ (HB [52629703875; 31124249834; 4658305774; 799795985; 506611408; 65147335; 18363891; 10856905; 1852879; 1143805; 224399; 127988; 12326; 1234; 407; 257; 35; 20; 0] (2 * j - 1) 1 3 (repeat (1, 2) (beta - 1)) 1)).
  { replace (2 * j - 2) with (S (2 * j - 3)) by lia.
    replace (2 * j - 1) with (S (S (2 * j - 3))) by lia.
    rewrite NUM68e'.
    apply (sTRANS2_1 [31124249834; 4658305774; 799795985; 506611408; 65147335; 18363891; 10856905; 1852879; 1143805; 224399; 127988; 12326; 1234; 407; 257; 35; 20; 0]
           52629703874 (2 * j - 3) 1 (repeat (1, 2) (beta - 1)) 1); lia. }
  replace (2 * j + beta - 2) with (2 * j - 1 + (beta - 1)) by lia.
  apply (CASCADE_POPFIN [52629703875; 31124249834; 4658305774; 799795985; 506611408; 65147335; 18363891; 10856905; 1852879; 1143805; 224399; 127988; 12326; 1234; 407; 257; 35; 20; 0] (2 * j - 1) beta); lia.
Qed.

(* ----------------------------------------------------------------- *)
(* TAIL2_END23: the strictly smaller residual core -- the totality  *)
(* of the TOP22 state for r22 = 2 * j, j >= 52629703878                *)
(* (r22 >= 105259407754), where the GRIND22 pair (r22 - 6, 2) at       *)
(* counter 52629703874 takes the DIPDESC boundary a twenty-third       *)
(* time.  A Definition (lemma parameter), never an axiom.          *)
(* ----------------------------------------------------------------- *)

Definition TAIL2_END23 : Prop :=
  forall j beta, 52629703878 <= j -> 2 <= beta ->
  exists pb A, beta <= A /\
    hsteps (HB [4658305774; 799795985; 506611408; 65147335; 18363891; 10856905; 1852879; 1143805; 224399; 127988; 12326; 1234; 407; 257; 35; 20; 0] 31124249834 1 52629703875
              ((2 * j, 2) :: (1, 1) :: repeat (1, 2) (beta - 1)) 1)
           (HB pb A 1 (2 * beta + 1) [] 1).

(* ----------------------------------------------------------------- *)
(* TAIL2_END22_of68: TAIL2_END22, modulo TAIL2_END23.  The j-range *)
(* splits at r22 = 2 * (j - 23522070581): the three small cases           *)
(* and band 22 are proved above; j - 23522070581 >= 52629703878 is the       *)
(* core.                                                            *)
(* ----------------------------------------------------------------- *)

Lemma TAIL2_END22_of68 : TAIL2_END23 -> TAIL2_END22.
Proof.
  intros H21 j beta Hj Hb.
  pose proof (TOP68_TO_TOP22 j beta Hj Hb) as Htop.
  destruct (le_lt_dec 52629703878 (j - 23522070581)) as [Hbig | Hsmall].
  - (* j22 = j - 23522070581 >= 52629703878: the core *)
    destruct (H21 (j - 23522070581) beta Hbig Hb)
      as [pb [A [Ha Hsteps]]].
    exists pb, A. split; [exact Ha |].
    exact (hsteps_trans _ _ _ Htop Hsteps).
  - destruct (le_lt_dec 4 (j - 23522070581)) as [Hband | Htiny].
    + (* band 22: j22 = j - 23522070581, 4 <= j22 <= (SH22 + 2) *)
      exists [52629703875; 31124249834; 4658305774; 799795985; 506611408; 65147335; 18363891; 10856905; 1852879; 1143805; 224399; 127988; 12326; 1234; 407; 257; 35; 20; 0],
        (2 * (j - 23522070581) + beta - 2).
      split; [lia |].
      assert (Hj2 : j - 23522070581 <= (52629703875 + 2)).
      { rewrite NUM68m in Hsmall.
        apply (proj1 (Nat.lt_succ_r _ _) Hsmall). }
      exact (hsteps_trans _ _ _ Htop
               (TOP68_BAND (j - 23522070581) beta Hband Hj2 Hb)).
    + (* tiny: j22 = j - 23522070581 <= 3; j22 >= 1 since 23522070582 <= j *)
      destruct (Nat.eq_dec (j - 23522070581) 1) as [He | Hne].
      * (* r22 = 2 *)
        rewrite He in Htop.
        exists [31124249835; 4658305774; 799795985; 506611408; 65147335; 18363891; 10856905; 1852879; 1143805; 224399; 127988; 12326; 1234; 407; 257; 35; 20; 0],
          (52629703876 + (beta - 1)).
        split; [rewrite NUM68n; lia |].
        exact (hsteps_trans _ _ _ Htop (TOP68_2 beta Hb)).
      * destruct (Nat.eq_dec (j - 23522070581) 2) as [He | Hne'].
        -- (* r22 = 4 *)
           rewrite He in Htop.
           exists [52629703875; 31124249834; 4658305774; 799795985; 506611408; 65147335; 18363891; 10856905; 1852879; 1143805; 224399; 127988; 12326; 1234; 407; 257; 35; 20; 0], (beta + 2).
           split; [lia |].
           exact (hsteps_trans _ _ _ Htop (TOP68_4 beta Hb)).
        -- destruct (Nat.eq_dec (j - 23522070581) 3) as [He | Hne''].
           ++ (* r22 = 6 *)
              rewrite He in Htop.
              exists [52629703875; 31124249834; 4658305774; 799795985; 506611408; 65147335; 18363891; 10856905; 1852879; 1143805; 224399; 127988; 12326; 1234; 407; 257; 35; 20; 0], (beta + 4).
              split; [lia |].
              exact (hsteps_trans _ _ _ Htop (TOP68_6 beta Hb)).
           ++ (* j22 = 0, contradicting 23522070582 <= j *)
              exfalso.
              assert (H0 : j - 23522070581 = 0) by lia.
              rewrite NUM68m2 in Hj.
              lia.
Qed.

(* ----------------------------------------------------------------- *)
(* ESC_ERA_LAW_68: the phase-8 ESC era law at every even            *)
(* R >= 1278 (M >= 616), modulo TAIL2_END23 alone.                  *)
(* ----------------------------------------------------------------- *)

Lemma ESC_ERA_LAW_68 : TAIL2_END23 ->
  forall M beta, 616 <= M -> 2 <= beta ->
  exists n c pb a,
    run n (esc_src (2 * M + 52) (beta - 2)) = Some c
    /\ cfg_sim c (rcsec (false :: repeat true (S a) ++ enc pb)
                        (2 * beta + 2) [(1, 2)])
    /\ beta <= a.
Proof.
  intros H M beta HM Hb.
  apply (ESC_ERA_LAW_67 (TAIL2_END22_of68 H) M beta HM Hb).
Qed.

(* ----------------------------------------------------------------- *)
(* Assumption audit                                                  *)
(* ----------------------------------------------------------------- *)
Print Assumptions TOP68_BAND.
Print Assumptions TAIL2_END22_of68.
Print Assumptions ESC_ERA_LAW_68.
